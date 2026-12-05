module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Didier Henrion, Alessandro Rudi, "Solving
   Moment and Polynomial Optimization Problems on Sobolev Spaces", arXiv:2401.07734v3,
   https://arxiv.org/abs/2401.07734, DOI: https://doi.org/10.1137/24m163133x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_07734.PutinarEllipsoid
public import Papers.arxiv_2401_07734.KernelPOP
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
public import Mathlib.Topology.ContinuousMap.Algebra

import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Topology.UniformSpace.UniformApproximation

/-!
# Algebraic Sobolev POP Objective Functional, Proposition 10, and Uniform Harmonic Truncation

Formalization of Section 5.2 (Algebraic Sobolev POP, Proposition 10, Fourier monomial expansion
`\eqref{mlf}`, uniform harmonic truncation on `fourierEllipsoidReal`, and the `m = 0` erratum
witness for Example 5.2.1) of Didier Henrion and Alessandro Rudi, *Solving Moment and Polynomial
Optimization Problems on Sobolev Spaces*, arXiv:2401.07734v3
(`sobolevmoments-arxiv3.tex`, lines 404–443 and 497–510).

## Source correspondence

* Section 5.2, Proposition 10 (lines 404–427): `evalDerivTorusReal`, `lipschitzWith_evalDerivAt`,
  `algSobolevObj`, `algSobolevObjLinfty`, `algSobolevObj_bddOn_sobolevBallReal`,
  `algSobolevObj_bddOn_sobolevBallReal_of_paper_hyp`, `continuous_algSobolevObj`.
* Fourier expansion `\eqref{mlf}` and harmonic truncation (lines 429–443):
  `functionalMoment`, `monomial_functional_tsum`, `truncSobolevReal`, `algTruncPoly`,
  `uniform_tendsto_algTruncPoly`, `continuousOn_algFourierObj`.
* Example 5.2.1 (`\label{sec:example-algebraic-pop}`, line 500):
  `exists_sobolevBallReal_zero_not_summable_fourier`,
  `unbounded_evalZero_on_sobolevBallReal_zero`.

## Formalization Notes

* Example 5.2.1 (line 500) evaluates `f(0) = ∑_{a ∈ ℤ} c_a` on the unit ball of `H^0(T) = L^2(T)`.
  Pointwise evaluation is neither summable nor bounded on `H^0(T)`
  (`exists_sobolevBallReal_zero_not_summable_fourier`,
  `unbounded_evalZero_on_sobolevBallReal_zero`); supercritical regularity `m ≥ 1` (`n < 2 * m`)
  is required.

All proofs use standard Lean axioms.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Topology
open scoped ENNReal

namespace Papers.arxiv_2401_07734

/-! ### 1. Continuous Partial Derivatives `D^α f` on `TorusSobolevReal n m` -/

section PartialDerivatives
variable {n m : ℕ}
/-- Total order `|α| = ∑ i, α i` of a multi-index `α : Fin n → ℕ`. -/
def multiIndexOrder (α : Fin n → ℕ) : ℕ := ∑ i : Fin n, α i
theorem multiIndexOrder_def (α : Fin n → ℕ) : multiIndexOrder α = ∑ i : Fin n, α i := by rfl
@[simp] theorem multiIndexOrder_zero (n : ℕ) : multiIndexOrder (0 : Fin n → ℕ) = 0 := by
  simp [multiIndexOrder_def]
/-- Fourier multiplier `∏ i, (2πi a_i)^(α i)` corresponding to partial differentiation `D^α`. -/
def derivFactor (α : Fin n → ℕ) (a : Fin n → ℤ) : ℂ :=
  ∏ i : Fin n, (2 * Real.pi * Complex.I * (a i : ℂ)) ^ α i
theorem derivFactor_def (α : Fin n → ℕ) (a : Fin n → ℤ) :
    derivFactor α a = ∏ i : Fin n, (2 * Real.pi * Complex.I * (a i : ℂ)) ^ α i := by rfl
@[simp] theorem derivFactor_zero (a : Fin n → ℤ) : derivFactor (0 : Fin n → ℕ) a = 1 := by
  simp [derivFactor_def]
theorem derivFactor_neg (α : Fin n → ℕ) (a : Fin n → ℤ) :
    derivFactor α (-a) = starRingEnd ℂ (derivFactor α a) := by
  rw [derivFactor_def, derivFactor_def, map_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_; rw [map_pow]; congr 1
  simp only [Pi.neg_apply, Int.cast_neg, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
    map_intCast]; ring
theorem norm_derivFactor_le (α : Fin n → ℕ) (a : Fin n → ℤ) :
    ‖derivFactor α a‖ ≤
      (2 * Real.pi) ^ multiIndexOrder α * Real.sqrt (sobolevWeight n (multiIndexOrder α) a) := by
  rw [derivFactor_def, norm_prod, multiIndexOrder_def, sobolevWeight_def]
  have h1 : (0 : ℝ) ≤ 1 + ∑ j : Fin n, (a j : ℝ) ^ 2 := by positivity
  have hpow : (Real.sqrt (1 + ∑ j : Fin n, (a j : ℝ) ^ 2)) ^ (∑ i : Fin n, α i) =
      Real.sqrt ((1 + ∑ j : Fin n, (a j : ℝ) ^ 2) ^ (∑ i : Fin n, α i)) := by
    rw [← Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg _) _), ← pow_mul, mul_comm, pow_mul,
      Real.sq_sqrt h1]
  rw [← hpow, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_mul_distrib]
  gcongr with i _
  rw [norm_pow, norm_mul, norm_mul, norm_mul, norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_I, mul_one, Complex.norm_intCast, mul_pow]
  gcongr; refine Real.le_sqrt_of_sq_le ?_; rw [sq_abs]
  linarith [Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j : ℝ)) (Finset.mem_univ i)]
private theorem tsum_mul_le_sqrt_mul_sqrt {ι : Type*} {u v : ι → ℝ} (hu0 : ∀ i, 0 ≤ u i)
    (hv0 : ∀ i, 0 ≤ v i) (hu : Summable fun i ↦ u i ^ 2) (hv : Summable fun i ↦ v i ^ 2) :
    Summable (fun i ↦ u i * v i) ∧
      ∑' i, u i * v i ≤ Real.sqrt (∑' i, u i ^ 2) * Real.sqrt (∑' i, v i ^ 2) := by
  have huv : Summable fun i ↦ u i * v i := Summable.of_nonneg_of_le
    (fun i ↦ mul_nonneg (hu0 i) (hv0 i)) (fun i ↦ by nlinarith [sq_nonneg (u i - v i)])
    ((hu.add hv).mul_left (1 / 2 : ℝ))
  refine ⟨huv, ?_⟩
  set A := ∑' i, u i ^ 2; set B := ∑' i, v i ^ 2
  have hA : 0 ≤ A := tsum_nonneg fun i ↦ sq_nonneg (u i)
  have hquad (t : ℝ) : 0 ≤ t ^ 2 * A - 2 * t * (∑' i, u i * v i) + B := by
    rw [← (((hu.hasSum.mul_left (t ^ 2)).sub (huv.hasSum.mul_left (2 * t))).add hv.hasSum).tsum_eq]
    exact tsum_nonneg fun i ↦ by nlinarith [sq_nonneg (t * u i - v i)]
  by_cases hA0 : A = 0
  · have hS0 : ∑' i, u i * v i = 0 := by
      have hnn : 0 ≤ ∑' i, u i * v i := tsum_nonneg fun i ↦ mul_nonneg (hu0 i) (hv0 i)
      by_contra hne; have hpos : 0 < ∑' i, u i * v i := lt_of_le_of_ne hnn (Ne.symm hne)
      have h := hquad ((B + 1) / (2 * ∑' i, u i * v i)); rw [hA0, mul_zero, zero_sub] at h
      have hne2 : 2 * ∑' i, u i * v i ≠ 0 := by positivity
      field_simp [hne2] at h; linarith
    rw [hS0, hA0, Real.sqrt_zero, zero_mul]
  · have hApos : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
    have hmul := mul_nonneg hA (hquad ((∑' i, u i * v i) / A))
    field_simp [hApos.ne'] at hmul; rw [← Real.sqrt_mul hA]
    exact Real.le_sqrt_of_sq_le (by linarith)
private theorem sobolevWeight_split {k : ℕ} (hk : k ≤ m) (a : Fin n → ℤ) :
    sobolevWeight n m a = sobolevWeight n k a * sobolevWeight n (m - k) a := by
  rw [sobolevWeight_def, sobolevWeight_def, sobolevWeight_def, ← pow_add, Nat.add_sub_of_le hk]
private theorem weighted_cs_bound {w g : (Fin n → ℤ) → ℝ} {C : ℝ} (hC : 0 ≤ C) (hw0 : ∀ a, 0 ≤ w a)
    (hg : Summable g) (hdom : ∀ a, (w a / Real.sqrt (sobolevWeight n m a)) ^ 2 ≤ C ^ 2 * g a)
    (f : TorusSobolev n m) : Summable (fun a ↦ w a * ‖f.coeff a‖) ∧
      ∑' a, w a * ‖f.coeff a‖ ≤ C * Real.sqrt (∑' a, g a) * ‖f‖ := by
  let u : (Fin n → ℤ) → ℝ := fun a ↦ w a / Real.sqrt (sobolevWeight n m a)
  let v : (Fin n → ℤ) → ℝ := fun a ↦ Real.sqrt (sobolevWeight n m a) * ‖f.coeff a‖
  have hu2 : Summable fun a ↦ u a ^ 2 :=
    Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hdom (hg.mul_left _)
  have hv2 : HasSum (fun a ↦ v a ^ 2) (‖f‖ ^ 2) := by
    convert hasSum_norm_sq f using 2 with a
    simp only [v, mul_pow, Real.sq_sqrt (sobolevWeight_nonneg n m a)]
  have hcs := tsum_mul_le_sqrt_mul_sqrt (fun a ↦ div_nonneg (hw0 a) (Real.sqrt_nonneg _))
    (fun _ ↦ mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) hu2 hv2.summable
  have hprod (a : Fin n → ℤ) : u a * v a = w a * ‖f.coeff a‖ := by
    have hpos : Real.sqrt (sobolevWeight n m a) ≠ 0 :=
      (Real.sqrt_pos.2 (sobolevWeight_pos n m a)).ne'
    simp only [u, v]; field_simp [hpos]
  refine ⟨hcs.1.congr hprod, ?_⟩
  rw [tsum_congr fun a ↦ (hprod a).symm]
  have hu_le : Real.sqrt (∑' a, u a ^ 2) ≤ C * Real.sqrt (∑' a, g a) :=
    (Real.sqrt_le_sqrt ((hu2.tsum_le_tsum hdom (hg.mul_left _)).trans_eq tsum_mul_left)).trans_eq
      (by rw [Real.sqrt_mul (sq_nonneg C), Real.sqrt_sq hC])
  exact hcs.2.trans (by
    rw [hv2.tsum_eq, Real.sqrt_sq (norm_nonneg f)]
    exact mul_le_mul_of_nonneg_right hu_le (norm_nonneg f))
/-- Explicit Sobolev-embedding constant `(2π)^|α| * √(∑_a w_{m-|α|,a}⁻¹)` for `D^α`. -/
def derivSobolevConst (n m : ℕ) (α : Fin n → ℕ) : ℝ :=
  (2 * Real.pi) ^ multiIndexOrder α *
    Real.sqrt (∑' a : Fin n → ℤ, (sobolevWeight n (m - multiIndexOrder α) a)⁻¹)
theorem derivSobolevConst_def (n m : ℕ) (α : Fin n → ℕ) :
    derivSobolevConst n m α = (2 * Real.pi) ^ multiIndexOrder α *
      Real.sqrt (∑' a : Fin n → ℤ, (sobolevWeight n (m - multiIndexOrder α) a)⁻¹) := by rfl
theorem derivSobolevConst_nonneg (n m : ℕ) (α : Fin n → ℕ) : 0 ≤ derivSobolevConst n m α := by
  rw [derivSobolevConst_def]; positivity
private theorem norm_derivFactor_div_sqrt_weight_sq (α : Fin n → ℕ) (hk : multiIndexOrder α ≤ m)
    (a : Fin n → ℤ) :
    (‖derivFactor α a‖ / Real.sqrt (sobolevWeight n m a)) ^ 2 ≤
      ((2 * Real.pi) ^ multiIndexOrder α) ^ 2 * (sobolevWeight n (m - multiIndexOrder α) a)⁻¹ := by
  have hw := sobolevWeight_pos n m a; have hwk := sobolevWeight_pos n (multiIndexOrder α) a
  have hwmk := sobolevWeight_pos n (m - multiIndexOrder α) a
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_derivFactor_le α a) 2
  rw [mul_pow, Real.sq_sqrt hwk.le] at h1
  rw [div_pow, Real.sq_sqrt hw.le, sobolevWeight_split hk a, div_le_iff₀ (mul_pos hwk hwmk)]
  exact h1.trans_eq (by field_simp [hwmk.ne'])
/-- For `n + 2 * |α| < 2 * m`, the differentiated Fourier series is absolutely summable, with
`ℓ¹` norm bounded by `derivSobolevConst n m α * ‖f‖`. -/
theorem summable_and_tsum_norm_derivFactor_mul_coeff_le (α : Fin n → ℕ)
    (hα : n + 2 * multiIndexOrder α < 2 * m) (f : TorusSobolev n m) :
    Summable (fun a : Fin n → ℤ ↦ ‖derivFactor α a * f.coeff a‖) ∧
      ∑' a : Fin n → ℤ, ‖derivFactor α a * f.coeff a‖ ≤ derivSobolevConst n m α * ‖f‖ := by
  simpa only [norm_mul, derivSobolevConst_def] using
    weighted_cs_bound (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ multiIndexOrder α)
      (fun _ ↦ norm_nonneg _)
      (summable_inv_sobolevWeight (by omega : n < 2 * (m - multiIndexOrder α)))
      (fun a ↦ norm_derivFactor_div_sqrt_weight_sq α (by omega) a) f
theorem summable_derivFactor_mul_coeff (α : Fin n → ℕ)
    (hα : n + 2 * multiIndexOrder α < 2 * m) (f : TorusSobolev n m) :
    Summable fun a : Fin n → ℤ ↦ ‖derivFactor α a * f.coeff a‖ :=
  (summable_and_tsum_norm_derivFactor_mul_coeff_le α hα f).1
theorem tsum_norm_derivFactor_mul_coeff_le (α : Fin n → ℕ)
    (hα : n + 2 * multiIndexOrder α < 2 * m) (f : TorusSobolev n m) :
    ∑' a : Fin n → ℤ, ‖derivFactor α a * f.coeff a‖ ≤ derivSobolevConst n m α * ‖f‖ :=
  (summable_and_tsum_norm_derivFactor_mul_coeff_le α hα f).2
private theorem summable_derivTerm (α : Fin n → ℕ) (hα : n + 2 * multiIndexOrder α < 2 * m)
    (f : TorusSobolev n m) :
    Summable fun a : Fin n → ℤ ↦ (derivFactor α a * f.coeff a) • UnitAddTorus.mFourier a :=
  Summable.of_norm ((summable_derivFactor_mul_coeff α hα f).congr fun a ↦ by
    rw [norm_smul, UnitAddTorus.mFourier_norm, mul_one])
/-- Complex-valued continuous partial derivative `D^α f ∈ C(Tⁿ, ℂ)` defined by its absolutely
convergent Fourier series `∑' a, (derivFactor α a * f.coeff a) • mFourier a`. -/
def evalDerivTorusComplex (n m : ℕ) (α : Fin n → ℕ)
    (_hα : n + 2 * multiIndexOrder α < 2 * m) (f : TorusSobolev n m) :
    C(UnitAddTorus (Fin n), ℂ) :=
  ∑' a : Fin n → ℤ, (derivFactor α a * f.coeff a) • UnitAddTorus.mFourier a

section EvalDeriv
variable (n m : ℕ) (α : Fin n → ℕ) (hα : n + 2 * multiIndexOrder α < 2 * m)
theorem evalDerivTorusComplex_def (f : TorusSobolev n m) :
    evalDerivTorusComplex n m α hα f =
      ∑' a : Fin n → ℤ, (derivFactor α a * f.coeff a) • UnitAddTorus.mFourier a := by rfl
theorem evalDerivTorusComplex_apply (f : TorusSobolev n m) (x : UnitAddTorus (Fin n)) :
    evalDerivTorusComplex n m α hα f x =
      ∑' a : Fin n → ℤ, derivFactor α a * f.coeff a * UnitAddTorus.mFourier a x := by
  rw [evalDerivTorusComplex_def]
  exact ((ContinuousMap.evalCLM ℂ x).hasSum (summable_derivTerm α hα f).hasSum).tsum_eq.symm
theorem evalDerivTorusComplex_im_eq_zero (f : TorusSobolevReal n m) (x : UnitAddTorus (Fin n)) :
    (evalDerivTorusComplex n m α hα (f : TorusSobolev n m) x).im = 0 := by
  rw [evalDerivTorusComplex_apply]
  let g : (Fin n → ℤ) → ℂ := fun a ↦
    derivFactor α a * (f : TorusSobolev n m).coeff a * UnitAddTorus.mFourier a x
  have hsum : Summable g := ((ContinuousMap.evalCLM ℂ x).hasSum
    (summable_derivTerm α hα (f : TorusSobolev n m)).hasSum).summable
  have hmap := (Complex.conjCLE.toContinuousLinearMap.hasSum hsum.hasSum).tsum_eq
  refine Complex.conj_eq_iff_im.1 ?_
  calc starRingEnd ℂ (∑' a, g a)
    _ = ∑' a, starRingEnd ℂ (g a) := by
        simpa only [ContinuousLinearEquiv.coe_coe, Complex.conjCLE_apply] using hmap.symm
    _ = ∑' a, g (-a) := tsum_congr fun a ↦ by
        simp only [g, derivFactor_neg, TorusSobolevReal.coeff_neg_eq_star, star_def,
          UnitAddTorus.mFourier_neg, map_mul]
    _ = ∑' a, g a := (Equiv.neg (Fin n → ℤ)).tsum_eq g
theorem norm_evalDerivTorusComplex_le (f : TorusSobolev n m) :
    ‖evalDerivTorusComplex n m α hα f‖ ≤ derivSobolevConst n m α * ‖f‖ := by
  rw [evalDerivTorusComplex_def]
  have hn : Summable fun a : Fin n → ℤ ↦
      ‖(derivFactor α a * f.coeff a) • UnitAddTorus.mFourier a‖ :=
    (summable_derivFactor_mul_coeff α hα f).congr fun a ↦
      by rw [norm_smul, UnitAddTorus.mFourier_norm, mul_one]
  refine (norm_tsum_le_tsum_norm hn).trans ?_
  rw [tsum_congr fun a ↦ by rw [norm_smul, UnitAddTorus.mFourier_norm, mul_one]]
  exact tsum_norm_derivFactor_mul_coeff_le α hα f
/-- Real-valued continuous partial derivative `D^α f ∈ C(Tⁿ, ℝ)` for `f ∈ TorusSobolevReal n m`
and `n + 2 * |α| < 2 * m`. -/
def evalDerivTorusReal (f : TorusSobolevReal n m) : C(UnitAddTorus (Fin n), ℝ) :=
  ⟨fun x ↦ (evalDerivTorusComplex n m α hα (f : TorusSobolev n m) x).re,
    Complex.continuous_re.comp (evalDerivTorusComplex n m α hα (f : TorusSobolev n m)).continuous⟩
theorem evalDerivTorusReal_def (f : TorusSobolevReal n m) (x : UnitAddTorus (Fin n)) :
    evalDerivTorusReal n m α hα f x =
      (evalDerivTorusComplex n m α hα (f : TorusSobolev n m) x).re := by rfl
theorem evalDerivTorusReal_apply (f : TorusSobolevReal n m) (x : UnitAddTorus (Fin n)) :
    evalDerivTorusReal n m α hα f x =
      (∑' a : Fin n → ℤ, derivFactor α a * (f : TorusSobolev n m).coeff a *
        UnitAddTorus.mFourier a x).re := by
  rw [evalDerivTorusReal_def, evalDerivTorusComplex_apply]
theorem ofReal_evalDerivTorusReal (f : TorusSobolevReal n m) (x : UnitAddTorus (Fin n)) :
    (evalDerivTorusReal n m α hα f x : ℂ) =
      evalDerivTorusComplex n m α hα (f : TorusSobolev n m) x :=
  Complex.ext (by simp [evalDerivTorusReal_def]) (by simp [evalDerivTorusComplex_im_eq_zero])
theorem norm_evalDerivTorusReal_le (f : TorusSobolevReal n m) :
    ‖evalDerivTorusReal n m α hα f‖ ≤ derivSobolevConst n m α * ‖f‖ :=
  (ContinuousMap.norm_le _
    (mul_nonneg (derivSobolevConst_nonneg n m α) (norm_nonneg f))).2 fun x ↦
    (Complex.abs_re_le_norm _).trans ((ContinuousMap.norm_coe_le_norm _ x).trans
      (norm_evalDerivTorusComplex_le n m α hα _))
private theorem evalDerivTorusComplex_add (f g : TorusSobolev n m) :
    evalDerivTorusComplex n m α hα (f + g) =
      evalDerivTorusComplex n m α hα f + evalDerivTorusComplex n m α hα g := by
  rw [evalDerivTorusComplex_def, evalDerivTorusComplex_def, evalDerivTorusComplex_def,
    ← ((summable_derivTerm α hα f).hasSum.add (summable_derivTerm α hα g).hasSum).tsum_eq]
  exact tsum_congr fun a ↦ by ext x; simp [add_coeff, mul_add, add_mul]
private theorem evalDerivTorusComplex_real_smul (r : ℝ) (f : TorusSobolev n m) :
    evalDerivTorusComplex n m α hα (r • f) = (r : ℂ) • evalDerivTorusComplex n m α hα f := by
  rw [evalDerivTorusComplex_def, evalDerivTorusComplex_def,
    ← ((summable_derivTerm α hα f).hasSum.const_smul (r : ℂ)).tsum_eq]
  exact tsum_congr fun a ↦ by rw [real_smul_coeff, smul_smul]; congr 1; ring
/-- Continuous `ℝ`-linear map `TorusSobolevReal n m →L[ℝ] C(Tⁿ, ℝ)` sending `f` to `D^α f`. -/
def evalDerivTorusRealCLM : TorusSobolevReal n m →L[ℝ] C(UnitAddTorus (Fin n), ℝ) :=
  LinearMap.mkContinuous
    { toFun := evalDerivTorusReal n m α hα
      map_add' := fun f g ↦ by
        ext x; change (evalDerivTorusComplex n m α hα ((f : TorusSobolev n m) + g) x).re = _
        rw [evalDerivTorusComplex_add]; rfl
      map_smul' := fun r f ↦ by
        ext x; change (evalDerivTorusComplex n m α hα (r • (f : TorusSobolev n m)) x).re = _
        rw [evalDerivTorusComplex_real_smul, ContinuousMap.smul_apply, smul_eq_mul,
          Complex.re_ofReal_mul]; rfl }
    (derivSobolevConst n m α) (norm_evalDerivTorusReal_le n m α hα)
@[simp] theorem evalDerivTorusRealCLM_apply (f : TorusSobolevReal n m) :
    evalDerivTorusRealCLM n m α hα f = evalDerivTorusReal n m α hα f := by rfl
theorem norm_evalDerivTorusRealCLM_le :
    ‖evalDerivTorusRealCLM n m α hα‖ ≤ derivSobolevConst n m α :=
  LinearMap.mkContinuous_norm_le _ (derivSobolevConst_nonneg n m α) _
/-- Pointwise evaluation of `D^α f` on `ℝⁿ` via the canonical torus quotient `ℝⁿ → Tⁿ`. -/
def evalDerivAt (f : TorusSobolevReal n m) (x : Fin n → ℝ) : ℝ :=
  evalDerivTorusReal n m α hα f (fun i ↦ (x i : AddCircle (1 : ℝ)))
theorem evalDerivAt_def (f : TorusSobolevReal n m) (x : Fin n → ℝ) :
    evalDerivAt n m α hα f x =
      evalDerivTorusReal n m α hα f (fun i ↦ (x i : AddCircle (1 : ℝ))) := by rfl
theorem evalDerivAt_periodic (f : TorusSobolevReal n m) (x : Fin n → ℝ) (k : Fin n → ℤ) :
    evalDerivAt n m α hα f (fun i ↦ x i + (k i : ℝ)) = evalDerivAt n m α hα f x := by
  rw [evalDerivAt_def, evalDerivAt_def]; congr 1; funext i
  rw [QuotientAddGroup.mk_add, show ((k i : ℝ) : AddCircle (1 : ℝ)) = 0 from
    (QuotientAddGroup.eq_zero_iff _).2 ⟨k i, by simp⟩, add_zero]

end EvalDeriv

private theorem mFourier_coe_eq_boxChar (a : Fin n → ℤ) (x : Fin n → ℝ) :
    UnitAddTorus.mFourier a (fun i ↦ (x i : AddCircle (1 : ℝ))) =
      PeriodicBox.boxChar (0 : Fin n → ℝ) (fun _ ↦ 1) a x := by
  rw [UnitAddTorus.mFourier, ContinuousMap.coe_mk, PeriodicBox.boxChar_def]
  have hfreq (i : Fin n) : PeriodicBox.freq (fun _ : Fin n ↦ (1 : ℝ)) a i = 2 * Real.pi * a i := by
    rw [PeriodicBox.freq_of_pos zero_lt_one, div_one]
  simp only [Pi.zero_apply, sub_zero, hfreq, fourier_coe_apply, Complex.ofReal_sum,
    Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast, Complex.ofReal_one,
    div_one, Finset.mul_sum, Complex.exp_sum]
  exact Finset.prod_congr rfl fun i _ ↦ by congr 1; ring
/-- For `α = 0`, `evalDerivAt` agrees identically with `evalTorusReal` from `KernelPOP`. -/
theorem evalDerivAt_zero (n m : ℕ) (h0 : n + 2 * multiIndexOrder (0 : Fin n → ℕ) < 2 * m)
    (f : TorusSobolevReal n m) (x : Fin n → ℝ) :
    evalDerivAt n m 0 h0 f x = evalTorusReal n m (by simpa using h0) f x := by
  rw [evalDerivAt_def, evalDerivTorusReal_apply, evalTorusReal_eq_periodicBox_eval_re,
    PeriodicBox.eval_def]
  congr 1; exact tsum_congr fun a ↦ by
    rw [derivFactor_zero, one_mul, toUnitPeriodicBox_coeff, mFourier_coe_eq_boxChar]
/-- Explicit coordinate-direction tuple of length `|α|` repeating standard basis vector `e_i`
`α i` times, matching the classical partial derivative `D^α`. -/
def multiIndexDirs (α : Fin n → ℕ) : Fin (multiIndexOrder α) → (Fin n → ℝ) :=
  fun r ↦ Pi.single (((Fintype.equivFinOfCardEq (α := Σ i : Fin n, Fin (α i)) (by
    simp [multiIndexOrder_def])).symm r).1) (1 : ℝ)
theorem multiIndexDirs_def (α : Fin n → ℕ) (r : Fin (multiIndexOrder α)) :
    multiIndexDirs α r = Pi.single (((Fintype.equivFinOfCardEq (α := Σ i : Fin n, Fin (α i)) (by
      simp [multiIndexOrder_def])).symm r).1) (1 : ℝ) := by rfl
/-- `evalDerivAt` coincides with the classical iterated Fréchet partial derivative of
`PeriodicBox.eval` along `multiIndexDirs α` whenever `n + 2 * |α| < 2 * m`. -/
theorem evalDerivAt_eq_iteratedFDeriv_periodicBox (n m : ℕ) (α : Fin n → ℕ)
    (hα : n + 2 * multiIndexOrder α < 2 * m) (f : TorusSobolevReal n m) (x : Fin n → ℝ) :
    (evalDerivAt n m α hα f x : ℂ) =
      iteratedFDeriv ℝ (multiIndexOrder α) (PeriodicBox.eval (0 : Fin n → ℝ) (fun _ ↦ 1)
        (toUnitPeriodicBox n m (f : TorusSobolev n m))) x (multiIndexDirs α) := by
  have hs : (n : ℝ) / 2 + (multiIndexOrder α : ℕ) < (m : ℝ) := by
    have h' : (n : ℝ) + 2 * (multiIndexOrder α : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hα
    linarith
  rw [evalDerivAt_def, ofReal_evalDerivTorusReal, evalDerivTorusComplex_apply,
    PeriodicBox.iteratedFDeriv_eval_apply (0 : Fin n → ℝ) (fun _ ↦ 1) hs
      (toUnitPeriodicBox n m (f : TorusSobolev n m)) x (multiIndexDirs α)]
  refine tsum_congr fun a ↦ ?_
  rw [toUnitPeriodicBox_coeff, mFourier_coe_eq_boxChar, PeriodicBox.iteratedFDeriv_boxChar_apply]
  have hprod : (∏ r : Fin (multiIndexOrder α), Complex.I * ((∑ j : Fin n,
      PeriodicBox.freq (fun i : Fin n ↦ (1 : ℝ) - (0 : Fin n → ℝ) i) a j *
        multiIndexDirs α r j : ℝ) : ℂ)) = derivFactor α a := by
    let e : (Σ i : Fin n, Fin (α i)) ≃ Fin (multiIndexOrder α) :=
      Fintype.equivFinOfCardEq (by simp [multiIndexOrder_def])
    rw [← Equiv.prod_comp e, Fintype.prod_sigma, derivFactor_def]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hterm (k : Fin (α i)) : Complex.I * ((∑ j : Fin n,
        PeriodicBox.freq (fun l : Fin n ↦ (1 : ℝ) - (0 : Fin n → ℝ) l) a j *
          multiIndexDirs α (e ⟨i, k⟩) j : ℝ) : ℂ) = 2 * Real.pi * Complex.I * (a i : ℂ) := by
      have hdir : multiIndexDirs α (e ⟨i, k⟩) = Pi.single i (1 : ℝ) := by
        simp [multiIndexDirs_def, e]
      rw [hdir, Finset.sum_eq_single i (fun j _ hji ↦ by rw [Pi.single_eq_of_ne hji, mul_zero])
        (fun hi ↦ absurd (Finset.mem_univ i) hi), Pi.single_eq_same, mul_one,
        PeriodicBox.freq_of_pos (by norm_num : (0 : ℝ) < 1 - 0)]; simp; ring
    simp_rw [hterm, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod]; ring
private theorem norm_exp_I_mul_sub_le (θ₁ θ₂ : ℝ) :
    ‖Complex.exp ((θ₁ : ℂ) * Complex.I) - Complex.exp ((θ₂ : ℂ) * Complex.I)‖ ≤ |θ₁ - θ₂| := by
  let g : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I)
  have hd (t : ℝ) : HasDerivAt g (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
    simpa [g] using ((Complex.ofRealCLM.hasDerivAt).mul_const Complex.I).cexp
  simpa [g, Real.norm_eq_abs] using Convex.norm_image_sub_le_of_norm_deriv_le (f := g)
    (s := Set.univ) (C := 1) (fun t _ ↦ (hd t).differentiableAt)
    (fun t _ ↦ by
      rw [(hd t).deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, Complex.norm_I, mul_one])
    convex_univ (Set.mem_univ θ₂) (Set.mem_univ θ₁)
/-- Explicit Lipschitz constant for `D^α f` on `ℝⁿ` when `n + 2 * (|α| + 1) < 2 * m`. -/
def derivLipschitzConst (n m : ℕ) (α : Fin n → ℕ) : ℝ :=
  (2 * Real.pi) ^ (multiIndexOrder α + 1) * (n : ℝ) *
    Real.sqrt (∑' a : Fin n → ℤ, (sobolevWeight n (m - (multiIndexOrder α + 1)) a)⁻¹)
theorem derivLipschitzConst_def (n m : ℕ) (α : Fin n → ℕ) :
    derivLipschitzConst n m α = (2 * Real.pi) ^ (multiIndexOrder α + 1) * (n : ℝ) *
      Real.sqrt (∑' a : Fin n → ℤ, (sobolevWeight n (m - (multiIndexOrder α + 1)) a)⁻¹) := by rfl
theorem derivLipschitzConst_nonneg (n m : ℕ) (α : Fin n → ℕ) : 0 ≤ derivLipschitzConst n m α := by
  rw [derivLipschitzConst_def]; positivity
/-- **Sobolev Lipschitz embedding (Proposition 10 proof step)**: when `n + 2 * (|α| + 1) < 2 * m`,
`D^α f` is globally Lipschitz on `ℝⁿ` with explicit Lipschitz constant proportional to `‖f‖`. -/
theorem lipschitzWith_evalDerivAt (α : Fin n → ℕ)
    (hα1 : n + 2 * (multiIndexOrder α + 1) < 2 * m) (f : TorusSobolevReal n m) :
    LipschitzWith ⟨derivLipschitzConst n m α * ‖f‖,
      mul_nonneg (derivLipschitzConst_nonneg n m α) (norm_nonneg f)⟩
      (evalDerivAt n m α (by omega) f) := by
  have hα : n + 2 * multiIndexOrder α < 2 * m := by omega
  let w : (Fin n → ℤ) → ℝ := fun a ↦
    2 * Real.pi * (n : ℝ) * Real.sqrt (1 + ∑ j : Fin n, (a j : ℝ) ^ 2) * ‖derivFactor α a‖
  have hdom (a : Fin n → ℤ) : (w a / Real.sqrt (sobolevWeight n m a)) ^ 2 ≤
      ((2 * Real.pi) ^ (multiIndexOrder α + 1) * (n : ℝ)) ^ 2 *
        (sobolevWeight n (m - (multiIndexOrder α + 1)) a)⁻¹ := by
    have hw := sobolevWeight_pos n m a; have hwk := sobolevWeight_pos n (multiIndexOrder α) a
    have hwk1 := sobolevWeight_pos n (multiIndexOrder α + 1) a
    have hwmk := sobolevWeight_pos n (m - (multiIndexOrder α + 1)) a
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (norm_derivFactor_le α a) 2
    rw [mul_pow, Real.sq_sqrt hwk.le] at h1
    have hpow : (1 + ∑ j : Fin n, (a j : ℝ) ^ 2) * sobolevWeight n (multiIndexOrder α) a =
        sobolevWeight n (multiIndexOrder α + 1) a := by
      rw [sobolevWeight_def, sobolevWeight_def, pow_succ']
    rw [div_pow, Real.sq_sqrt hw.le, sobolevWeight_split (by omega : multiIndexOrder α + 1 ≤ m) a,
      div_le_iff₀ (mul_pos hwk1 hwmk)]
    have hw_sq : w a ^ 2 = (2 * Real.pi) ^ 2 * (n : ℝ) ^ 2 *
        (1 + ∑ j : Fin n, (a j : ℝ) ^ 2) * ‖derivFactor α a‖ ^ 2 := by
      dsimp only [w]; rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
    rw [hw_sq]; refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq ?_
    have h1' : (2 * Real.pi) ^ 2 * (n : ℝ) ^ 2 * (1 + ∑ j : Fin n, (a j : ℝ) ^ 2) *
        (((2 * Real.pi) ^ multiIndexOrder α) ^ 2 * sobolevWeight n (multiIndexOrder α) a) =
        ((2 * Real.pi) ^ (multiIndexOrder α + 1) * (n : ℝ)) ^ 2 *
          sobolevWeight n (multiIndexOrder α + 1) a := by rw [← hpow, pow_succ]; ring
    rw [h1']; field_simp [hwmk.ne']
  have hcs := weighted_cs_bound (w := w)
    (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ (multiIndexOrder α + 1) * n) (fun _ ↦ by positivity)
    (summable_inv_sobolevWeight (by omega : n < 2 * (m - (multiIndexOrder α + 1)))) hdom
    (f : TorusSobolev n m)
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, evalDerivAt_def, evalDerivAt_def, evalDerivTorusReal_apply,
    evalDerivTorusReal_apply]
  have hsum_pt (z : Fin n → ℝ) : Summable fun a : Fin n → ℤ ↦ derivFactor α a *
      (f : TorusSobolev n m).coeff a *
        UnitAddTorus.mFourier a (fun i ↦ (z i : AddCircle (1 : ℝ))) :=
    ((ContinuousMap.evalCLM ℂ (fun i ↦ (z i : AddCircle (1 : ℝ)))).hasSum
      (summable_derivTerm α hα (f : TorusSobolev n m)).hasSum).summable
  rw [← Complex.sub_re, ← (hsum_pt x).tsum_sub (hsum_pt y), tsum_congr fun a ↦ (mul_sub _ _ _).symm]
  have hterm_le (a : Fin n → ℤ) : ‖derivFactor α a * (f : TorusSobolev n m).coeff a *
      (UnitAddTorus.mFourier a (fun i ↦ (x i : AddCircle (1 : ℝ))) -
        UnitAddTorus.mFourier a (fun i ↦ (y i : AddCircle (1 : ℝ))))‖ ≤
      (w a * ‖(f : TorusSobolev n m).coeff a‖) * dist x y := by
    have hbox (z : Fin n → ℝ) : UnitAddTorus.mFourier a (fun i ↦ (z i : AddCircle (1 : ℝ))) =
        Complex.exp (((2 * Real.pi * ∑ i : Fin n, (a i : ℝ) * z i : ℝ) : ℂ) * Complex.I) := by
      rw [mFourier_coe_eq_boxChar, PeriodicBox.boxChar_def]; congr 1
      have hf (i : Fin n) : PeriodicBox.freq (fun _ : Fin n ↦ (1 : ℝ)) a i = 2 * Real.pi * a i := by
        rw [PeriodicBox.freq_of_pos zero_lt_one, div_one]
      simp only [Pi.zero_apply, sub_zero, hf, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Complex.ofReal_sum, Complex.ofReal_intCast, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [norm_mul, hbox x, hbox y]
    have hlin : |2 * Real.pi * ∑ i : Fin n, (a i : ℝ) * x i -
        2 * Real.pi * ∑ i : Fin n, (a i : ℝ) * y i| ≤
        2 * Real.pi * (n : ℝ) * Real.sqrt (1 + ∑ j : Fin n, (a j : ℝ) ^ 2) * dist x y := by
      rw [← mul_sub, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi),
        ← Finset.sum_sub_distrib]
      have hsum_le : |∑ i : Fin n, ((a i : ℝ) * x i - (a i : ℝ) * y i)| ≤
          (n : ℝ) * Real.sqrt (1 + ∑ j : Fin n, (a j : ℝ) ^ 2) * dist x y :=
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
          (g := fun _ ↦ Real.sqrt (1 + ∑ j : Fin n, (a j : ℝ) ^ 2) * dist x y) fun i _ ↦ by
            rw [← mul_sub, abs_mul]
            have hai : (a i : ℝ) ^ 2 ≤ 1 + ∑ j : Fin n, (a j : ℝ) ^ 2 := by
              linarith [Finset.single_le_sum (fun j _ ↦ sq_nonneg (a j : ℝ)) (Finset.mem_univ i)]
            exact mul_le_mul (Real.le_sqrt_of_sq_le (by rwa [sq_abs]))
              (by rw [← Real.dist_eq]; exact dist_le_pi_dist x y i)
              (abs_nonneg _) (Real.sqrt_nonneg _)).trans_eq (by simp [mul_assoc]))
      exact (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left ((norm_exp_I_mul_sub_le _ _).trans hlin)
      (norm_nonneg _)).trans_eq (by simp only [w, norm_mul]; ring)
  have hnsum := Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le
    (hcs.1.mul_right (dist x y))
  have hcs' : ∑' a : Fin n → ℤ, w a * ‖(f : TorusSobolev n m).coeff a‖ ≤
      derivLipschitzConst n m α * ‖f‖ := by rw [derivLipschitzConst_def]; exact hcs.2
  exact ((Complex.abs_re_le_norm _).trans ((norm_tsum_le_tsum_norm hnsum).trans
    ((hnsum.tsum_le_tsum hterm_le (hcs.1.mul_right (dist x y))).trans_eq tsum_mul_right))).trans
    (mul_le_mul_of_nonneg_right hcs' dist_nonneg)

end PartialDerivatives

/-! ### 2. Algebraic Sobolev POP Objective Functional and Proposition 10 -/

section Proposition10
variable {n m l : ℕ}
/-- Maximum total derivative order `s = max_j |a_j|` of a tuple `a : Fin l → Fin n → ℕ`. -/
def maxDerivOrder (a : Fin l → Fin n → ℕ) : ℕ :=
  Finset.univ.sup fun j : Fin l ↦ multiIndexOrder (a j)
theorem maxDerivOrder_def (a : Fin l → Fin n → ℕ) :
    maxDerivOrder a = Finset.univ.sup fun j : Fin l ↦ multiIndexOrder (a j) := by rfl
theorem multiIndexOrder_le_maxDerivOrder (a : Fin l → Fin n → ℕ) (j : Fin l) :
    multiIndexOrder (a j) ≤ maxDerivOrder a :=
  Finset.le_sup (f := fun k : Fin l ↦ multiIndexOrder (a k)) (Finset.mem_univ j)
/-- Multi-index family `(0, a_1, ..., a_l)` indexing `(f, D^{a_1} f, ..., D^{a_l} f)`. -/
def augMultiIndex (a : Fin l → Fin n → ℕ) : Fin (l + 1) → (Fin n → ℕ) := Fin.cases (0 : Fin n → ℕ) a
theorem augMultiIndex_def (a : Fin l → Fin n → ℕ) :
    augMultiIndex a = Fin.cases (0 : Fin n → ℕ) a := by rfl
theorem multiIndexOrder_augMultiIndex_le (a : Fin l → Fin n → ℕ) (j : Fin (l + 1)) :
    multiIndexOrder (augMultiIndex a j) ≤ maxDerivOrder a :=
  Fin.cases (by simp [augMultiIndex_def]) (fun k ↦ multiIndexOrder_le_maxDerivOrder a k) j
/-- Each coordinate multi-index `augMultiIndex a j` inherits the supercriticality bound. -/
theorem augMultiIndex_supercritical (a : Fin l → Fin n → ℕ)
    (hm : n + 2 * maxDerivOrder a < 2 * m) (j : Fin (l + 1)) :
    n + 2 * multiIndexOrder (augMultiIndex a j) < 2 * m :=
  lt_of_le_of_lt
    (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (multiIndexOrder_augMultiIndex_le a j)) n) hm
/-- Tuple `(f, D^{a_1} f, ..., D^{a_l} f) : Fin (l + 1) → C(Tⁿ, ℝ)` for `n + 2 * s < 2 * m`. -/
def derivTuple (a : Fin l → Fin n → ℕ) (hm : n + 2 * maxDerivOrder a < 2 * m)
    (f : TorusSobolevReal n m) : Fin (l + 1) → C(UnitAddTorus (Fin n), ℝ) :=
  fun j ↦ evalDerivTorusReal n m (augMultiIndex a j) (augMultiIndex_supercritical a hm j) f
theorem derivTuple_def (a : Fin l → Fin n → ℕ) (hm : n + 2 * maxDerivOrder a < 2 * m)
    (f : TorusSobolevReal n m) (j : Fin (l + 1)) :
    derivTuple a hm f j =
      evalDerivTorusReal n m (augMultiIndex a j) (augMultiIndex_supercritical a hm j) f := by rfl
/-- Embed a constant-coefficient real polynomial into `MvPolynomial (Fin (l + 1)) C(Tⁿ, ℝ)`. -/
def constCoeffPoly (P₀ : MvPolynomial (Fin (l + 1)) ℝ) :
    MvPolynomial (Fin (l + 1)) C(UnitAddTorus (Fin n), ℝ) :=
  MvPolynomial.map (algebraMap ℝ C(UnitAddTorus (Fin n), ℝ)) P₀
theorem constCoeffPoly_def (P₀ : MvPolynomial (Fin (l + 1)) ℝ) :
    constCoeffPoly (n := n) P₀ =
      MvPolynomial.map (algebraMap ℝ C(UnitAddTorus (Fin n), ℝ)) P₀ := by rfl
/-- Bounded linear functional `g ↦ ∫ x, g x ∂σ` on `C(Tⁿ, ℝ)` for any finite Borel measure `σ`
(covering `\eqref{sp}` and Dirac measures such as `δ₀` in Example 5.2.1). -/
def integralFunctional (σ : Measure (UnitAddTorus (Fin n))) [IsFiniteMeasure σ] :
    StrongDual ℝ C(UnitAddTorus (Fin n), ℝ) :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ ∫ x, g x ∂σ
      map_add' := fun g₁ g₂ ↦ integral_add
        (g₁.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (g₂.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      map_smul' := fun r g ↦ by simpa [smul_eq_mul] using integral_const_mul r (fun x ↦ g x) }
    (σ Set.univ).toReal fun g ↦ by
      rw [Real.norm_eq_abs]
      calc |∫ x, g x ∂σ|
        _ ≤ ∫ x, ‖g x‖ ∂σ := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (f := fun x ↦ g x) (μ := σ)
        _ ≤ ∫ _x, ‖g‖ ∂σ := integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _)
            (integrable_const _) (ae_of_all _ fun x ↦ ContinuousMap.norm_coe_le_norm g x)
        _ = (σ Set.univ).toReal * ‖g‖ := by simp [Measure.real]
@[simp] theorem integralFunctional_apply (σ : Measure (UnitAddTorus (Fin n)))
    [IsFiniteMeasure σ] (g : C(UnitAddTorus (Fin n), ℝ)) :
    integralFunctional σ g = ∫ x, g x ∂σ := by rfl
/-- Uniform embedding constant `C_max = max_j derivSobolevConst n m (augMultiIndex a j)`. -/
def derivTupleConst (a : Fin l → Fin n → ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j : Fin (l + 1) ↦
    derivSobolevConst n m (augMultiIndex a j)
theorem derivTupleConst_def (a : Fin l → Fin n → ℕ) :
    derivTupleConst (m := m) a = Finset.univ.sup' Finset.univ_nonempty fun j : Fin (l + 1) ↦
      derivSobolevConst n m (augMultiIndex a j) := by rfl
theorem derivTupleConst_nonneg (a : Fin l → Fin n → ℕ) : 0 ≤ derivTupleConst (m := m) a :=
  (derivSobolevConst_nonneg n m (augMultiIndex a 0)).trans
    (Finset.le_sup' (f := fun j : Fin (l + 1) ↦ derivSobolevConst n m (augMultiIndex a j))
      (Finset.mem_univ (0 : Fin (l + 1))))
theorem norm_derivTuple_le (a : Fin l → Fin n → ℕ) (hm : n + 2 * maxDerivOrder a < 2 * m)
    (f : TorusSobolevReal n m) (j : Fin (l + 1)) :
    ‖derivTuple a hm f j‖ ≤ derivTupleConst (m := m) a * ‖f‖ :=
  (norm_evalDerivTorusReal_le n m _ _ f).trans (mul_le_mul_of_nonneg_right
    (Finset.le_sup' (f := fun k : Fin (l + 1) ↦ derivSobolevConst n m (augMultiIndex a k))
      (Finset.mem_univ j)) (norm_nonneg f))

section AlgObj
variable (L : StrongDual ℝ C(UnitAddTorus (Fin n), ℝ))
  (P : MvPolynomial (Fin (l + 1)) C(UnitAddTorus (Fin n), ℝ)) (a : Fin l → Fin n → ℕ)
/-- The continuous function `p(f, D^{a_1} f, ..., D^{a_l} f) ∈ C(Tⁿ, ℝ)`. -/
def algSobolevEval (hm : n + 2 * maxDerivOrder a < 2 * m) (f : TorusSobolevReal n m) :
    C(UnitAddTorus (Fin n), ℝ) := MvPolynomial.eval (derivTuple a hm f) P
theorem algSobolevEval_def (hm : n + 2 * maxDerivOrder a < 2 * m) (f : TorusSobolevReal n m) :
    algSobolevEval P a hm f = MvPolynomial.eval (derivTuple a hm f) P := by rfl
/-- Algebraic Sobolev POP objective functional `f ↦ L(p(f, D^{a_1} f, ..., D^{a_l} f))`
(`\eqref{aspop}`, line 408) for a bounded linear functional `L : StrongDual ℝ C(Tⁿ, ℝ)`. -/
def algSobolevObj (hm : n + 2 * maxDerivOrder a < 2 * m) (f : TorusSobolevReal n m) : ℝ :=
  L (algSobolevEval P a hm f)
theorem algSobolevObj_def (hm : n + 2 * maxDerivOrder a < 2 * m) (f : TorusSobolevReal n m) :
    algSobolevObj L P a hm f = L (algSobolevEval P a hm f) := by rfl
/-- Explicit polynomial-in-`‖f‖` bound on `‖algSobolevEval P a hm f‖` for all `f ∈ H^m(Tⁿ; ℝ)`. -/
theorem norm_algSobolevEval_le (hm : n + 2 * maxDerivOrder a < 2 * m) (f : TorusSobolevReal n m) :
    ‖algSobolevEval P a hm f‖ ≤
      ∑ s ∈ P.support, ‖P.coeff s‖ * (derivTupleConst (m := m) a * ‖f‖) ^ (s.sum fun _ e ↦ e) := by
  rw [algSobolevEval_def, MvPolynomial.eval_eq']
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  calc ‖P.coeff s * ∏ i : Fin (l + 1), derivTuple a hm f i ^ s i‖
    _ ≤ ‖P.coeff s‖ * ∏ i : Fin (l + 1), ‖derivTuple a hm f i ^ s i‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (Finset.norm_prod_le _ _) (norm_nonneg _))
    _ ≤ ‖P.coeff s‖ * ∏ i : Fin (l + 1), (derivTupleConst (m := m) a * ‖f‖) ^ s i := by
        gcongr with i _
        exact (norm_pow_le _ _).trans
          (pow_le_pow_left₀ (norm_nonneg _) (norm_derivTuple_le a hm f i) _)
    _ = ‖P.coeff s‖ * (derivTupleConst (m := m) a * ‖f‖) ^ (s.sum fun _ e ↦ e) := by
        congr 1; rw [Finset.prod_pow_eq_pow_sum, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
/-- Explicit polynomial-in-`‖f‖` bound on `|algSobolevObj L P a hm f|` for all `f ∈ H^m(Tⁿ; ℝ)`. -/
theorem abs_algSobolevObj_le (hm : n + 2 * maxDerivOrder a < 2 * m) (f : TorusSobolevReal n m) :
    |algSobolevObj L P a hm f| ≤ ‖L‖ * ∑ s ∈ P.support,
      ‖P.coeff s‖ * (derivTupleConst (m := m) a * ‖f‖) ^ (s.sum fun _ e ↦ e) := by
  rw [algSobolevObj_def, ← Real.norm_eq_abs]
  exact (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (norm_algSobolevEval_le P a hm f) (norm_nonneg L))
/-- **Proposition 10 (sharp supercritical bound)**: when `n + 2 * s < 2 * m`, the algebraic Sobolev
POP objective functional `algSobolevObj L P a hm` is uniformly bounded on `sobolevBallReal n m`. -/
theorem algSobolevObj_bddOn_sobolevBallReal (hm : n + 2 * maxDerivOrder a < 2 * m) :
    ∃ M : ℝ, ∀ f ∈ sobolevBallReal n m, |algSobolevObj L P a hm f| ≤ M := by
  refine ⟨‖L‖ * ∑ s ∈ P.support, ‖P.coeff s‖ * (derivTupleConst (m := m) a) ^ (s.sum fun _ e ↦ e),
    fun f hf ↦ (abs_algSobolevObj_le L P a hm f).trans
      (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (mul_nonneg (derivTupleConst_nonneg a) (norm_nonneg f))
          (mul_le_of_le_one_right (derivTupleConst_nonneg a) (mem_sobolevBallReal_iff.1 hf)) _)
        (norm_nonneg _)) (norm_nonneg L))⟩
/-- **Proposition 10 (literal paper hypothesis `m ≥ s + n / 2 + 1`)**: when
`(maxDerivOrder a : ℝ) + (n : ℝ) / 2 + 1 ≤ (m : ℝ)`, `n + 2 * s < 2 * m` holds automatically and
`algSobolevObj` is bounded on `sobolevBallReal n m`. -/
theorem algSobolevObj_bddOn_sobolevBallReal_of_paper_hyp
    (hm_paper : (maxDerivOrder a : ℝ) + (n : ℝ) / 2 + 1 ≤ (m : ℝ)) :
    ∃ M : ℝ, ∀ f ∈ sobolevBallReal n m, |algSobolevObj L P a
      (by exact_mod_cast (show (n : ℝ) + 2 * maxDerivOrder a < 2 * m by linarith)) f| ≤ M :=
  algSobolevObj_bddOn_sobolevBallReal L P a
    (by exact_mod_cast (show (n : ℝ) + 2 * maxDerivOrder a < 2 * m by linarith))
/-- Continuity of `algSobolevEval P a hm : TorusSobolevReal n m → C(Tⁿ, ℝ)`. -/
theorem continuous_algSobolevEval (hm : n + 2 * maxDerivOrder a < 2 * m) :
    Continuous (algSobolevEval P a hm) := by
  have heq : algSobolevEval P a hm = fun f ↦ ∑ s ∈ P.support, P.coeff s * ∏ i : Fin (l + 1),
      (evalDerivTorusRealCLM n m (augMultiIndex a i)
        (augMultiIndex_supercritical a hm i) f) ^ s i := by
    funext f; rw [algSobolevEval_def, MvPolynomial.eval_eq']; rfl
  rw [heq]
  exact continuous_finsetSum _ fun s _ ↦ continuous_const.mul (continuous_finsetProd _ fun i _ ↦
    (evalDerivTorusRealCLM n m (augMultiIndex a i)
      (augMultiIndex_supercritical a hm i)).continuous.pow (s i))
/-- Continuity of `algSobolevObj L P a hm : TorusSobolevReal n m → ℝ`. -/
theorem continuous_algSobolevObj (hm : n + 2 * maxDerivOrder a < 2 * m) :
    Continuous (algSobolevObj L P a hm) :=
  L.continuous.comp (continuous_algSobolevEval P a hm)

end AlgObj

/-- Algebraic Sobolev POP objective functional for `L_inf : StrongDual ℝ (Lp ℝ ∞ volume)`,
composed with `ContinuousMap.toLp ∞ volume ℝ : C(Tⁿ, ℝ) →L[ℝ] Lp ℝ ∞ volume`. -/
def algSobolevObjLinfty
    (L_inf : StrongDual ℝ (Lp ℝ ∞ (volume : Measure (UnitAddTorus (Fin n)))))
    (P : MvPolynomial (Fin (l + 1)) C(UnitAddTorus (Fin n), ℝ))
    (a : Fin l → Fin n → ℕ) (hm : n + 2 * maxDerivOrder a < 2 * m) (f : TorusSobolevReal n m) : ℝ :=
  algSobolevObj (L_inf.comp (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus (Fin n))) ℝ))
    P a hm f
theorem algSobolevObjLinfty_def
    (L_inf : StrongDual ℝ (Lp ℝ ∞ (volume : Measure (UnitAddTorus (Fin n)))))
    (P : MvPolynomial (Fin (l + 1)) C(UnitAddTorus (Fin n), ℝ))
    (a : Fin l → Fin n → ℕ) (hm : n + 2 * maxDerivOrder a < 2 * m) (f : TorusSobolevReal n m) :
    algSobolevObjLinfty L_inf P a hm f =
      L_inf (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus (Fin n))) ℝ
        (algSobolevEval P a hm f)) := by rfl
/-- **Proposition 10 (`L^∞(Tⁿ)` dual functional)**: for any `L_inf : StrongDual ℝ (Lp ℝ ∞ volume)`,
`algSobolevObjLinfty L_inf P a hm` is uniformly bounded on `sobolevBallReal n m`. -/
theorem algSobolevObjLinfty_bddOn_sobolevBallReal
    (L_inf : StrongDual ℝ (Lp ℝ ∞ (volume : Measure (UnitAddTorus (Fin n)))))
    (P : MvPolynomial (Fin (l + 1)) C(UnitAddTorus (Fin n), ℝ))
    (a : Fin l → Fin n → ℕ) (hm : n + 2 * maxDerivOrder a < 2 * m) :
    ∃ M : ℝ, ∀ f ∈ sobolevBallReal n m, |algSobolevObjLinfty L_inf P a hm f| ≤ M :=
  algSobolevObj_bddOn_sobolevBallReal
    (L_inf.comp (ContinuousMap.toLp ∞ (volume : Measure (UnitAddTorus (Fin n))) ℝ)) P a hm

end Proposition10

/-! ### 3. Fourier Expansion `\eqref{mlf}` and Uniform Harmonic Truncation -/

section HarmonicTruncation
variable {n m l : ℕ}
private theorem neg_mem_modeBoxInt_iff {ρ : ℕ} {a : Fin n → ℤ} :
    -a ∈ modeBoxInt n ρ ↔ a ∈ modeBoxInt n ρ := by simp [mem_modeBoxInt_iff]
/-- Harmonic truncation of `f : TorusSobolev n m` keeping only Fourier modes in `modeBoxInt n ρ`. -/
def truncSobolev (n m ρ : ℕ) (f : TorusSobolev n m) : TorusSobolev n m where
  coeff a := if a ∈ modeBoxInt n ρ then f.coeff a else 0
  memℓp := f.memℓp.mono' fun a ↦ by
    by_cases ha : a ∈ modeBoxInt n ρ
    · simp only [ha, ↓reduceIte, le_rfl]
    · simp only [ha, ↓reduceIte, smul_zero, norm_zero, norm_nonneg]
@[simp] theorem truncSobolev_coeff (n m ρ : ℕ) (f : TorusSobolev n m) (a : Fin n → ℤ) :
    (truncSobolev n m ρ f).coeff a = if a ∈ modeBoxInt n ρ then f.coeff a else 0 := by rfl
theorem norm_truncSobolev_le (n m ρ : ℕ) (f : TorusSobolev n m) :
    ‖truncSobolev n m ρ f‖ ≤ ‖f‖ := by
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
  rw [norm_sq_eq_tsum_weighted, norm_sq_eq_tsum_weighted]
  refine (hasSum_norm_sq _).summable.tsum_le_tsum (fun a ↦ ?_) (hasSum_norm_sq f).summable
  by_cases ha : a ∈ modeBoxInt n ρ
  · simp only [truncSobolev_coeff, ha, ↓reduceIte, le_rfl]
  · simp only [truncSobolev_coeff, ha, ↓reduceIte, norm_zero, zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg (sobolevWeight_nonneg n m a) (sq_nonneg _)
/-- Harmonic truncation of `f : TorusSobolevReal n m` keeping only modes in `modeBoxInt n ρ`. -/
def truncSobolevReal (n m ρ : ℕ) (f : TorusSobolevReal n m) : TorusSobolevReal n m :=
  ⟨truncSobolev n m ρ (f : TorusSobolev n m),
    (mem_torusSobolevRealSubmodule_iff n m _).2 fun a ↦ by
      have hna : -a ∈ modeBoxInt n ρ ↔ a ∈ modeBoxInt n ρ := neg_mem_modeBoxInt_iff
      by_cases ha : a ∈ modeBoxInt n ρ
      · simp only [truncSobolev_coeff, ha, hna.2 ha, ↓reduceIte, TorusSobolevReal.coeff_neg_eq_star]
      · simp only [truncSobolev_coeff, ha, mt hna.1 ha, ↓reduceIte, star_zero]⟩
@[simp] theorem coe_truncSobolevReal (n m ρ : ℕ) (f : TorusSobolevReal n m) :
    (truncSobolevReal n m ρ f : TorusSobolev n m) =
      truncSobolev n m ρ (f : TorusSobolev n m) := by rfl
theorem norm_truncSobolevReal_le (n m ρ : ℕ) (f : TorusSobolevReal n m) :
    ‖truncSobolevReal n m ρ f‖ ≤ ‖f‖ := norm_truncSobolev_le n m ρ (f : TorusSobolev n m)
theorem truncSobolevReal_mem_sobolevBallReal {ρ : ℕ} {f : TorusSobolevReal n m}
    (hf : f ∈ sobolevBallReal n m) : truncSobolevReal n m ρ f ∈ sobolevBallReal n m :=
  mem_sobolevBallReal_iff.2
    ((norm_truncSobolevReal_le n m ρ f).trans (mem_sobolevBallReal_iff.1 hf))
theorem fourierTransformReal_truncSobolevReal (n m ρ : ℕ) (f : TorusSobolevReal n m) :
    fourierTransformReal n m (truncSobolevReal n m ρ f) =
      truncModeLpReal n ρ (fourierTransformReal n m f) := by
  apply Subtype.ext; ext a; simp [truncModeLpReal_apply]
theorem invFourierEllipsoidReal_truncModeLpReal {ρ : ℕ} {c : LpReal n}
    (hc : c ∈ fourierEllipsoidReal n m) :
    invFourierEllipsoidReal n m (truncModeLpReal n ρ c) =
      truncSobolevReal n m ρ (invFourierEllipsoidReal n m c) := by
  have hft : fourierTransformReal n m (truncSobolevReal n m ρ (invFourierEllipsoidReal n m c)) =
      truncModeLpReal n ρ c := by
    rw [fourierTransformReal_truncSobolevReal, fourierTransformReal_invFourierEllipsoidReal hc]
  rw [← hft, invFourierEllipsoidReal_fourierTransformReal
    (truncSobolevReal_mem_sobolevBallReal (invFourierEllipsoidReal_mem_sobolevBallReal hc))]
theorem evalDerivTorusComplex_truncSobolev (n m ρ : ℕ) (α : Fin n → ℕ)
    (hα : n + 2 * multiIndexOrder α < 2 * m) (f : TorusSobolev n m) :
    evalDerivTorusComplex n m α hα (truncSobolev n m ρ f) =
      ∑ a ∈ modeBoxInt n ρ, (derivFactor α a * f.coeff a) • UnitAddTorus.mFourier a := by
  rw [evalDerivTorusComplex_def, tsum_eq_sum (s := modeBoxInt n ρ) fun a ha ↦ by
      ext x; simp [truncSobolev_coeff, ha]]
  exact Finset.sum_congr rfl fun a ha ↦ by simp only [truncSobolev_coeff, ha, ↓reduceIte]
private theorem summable_tail_inv_sobolevWeight {k : ℕ} (hk : n < 2 * k) (ρ : ℕ) :
    Summable fun a : Fin n → ℤ ↦
      if a ∈ modeBoxInt n ρ then 0 else (sobolevWeight n k a)⁻¹ :=
  Summable.of_nonneg_of_le
    (fun a ↦ by split_ifs <;> [exact le_rfl; exact inv_nonneg.2 (sobolevWeight_nonneg _ _ a)])
    (fun a ↦ by split_ifs <;> [exact inv_nonneg.2 (sobolevWeight_nonneg _ _ a); exact le_rfl])
    (summable_inv_sobolevWeight hk)
/-- Explicit tail-norm bound for harmonic truncation error of `D^α f` in `C(Tⁿ, ℝ)`. -/
theorem norm_evalDerivTorusReal_trunc_sub_le (n m ρ : ℕ) (α : Fin n → ℕ)
    (hα : n + 2 * multiIndexOrder α < 2 * m) (f : TorusSobolevReal n m) :
    ‖evalDerivTorusReal n m α hα (truncSobolevReal n m ρ f) - evalDerivTorusReal n m α hα f‖ ≤
      (2 * Real.pi) ^ multiIndexOrder α * Real.sqrt (∑' a : Fin n → ℤ,
        if a ∈ modeBoxInt n ρ then 0 else (sobolevWeight n (m - multiIndexOrder α) a)⁻¹) * ‖f‖ := by
  have hlin : evalDerivTorusReal n m α hα (truncSobolevReal n m ρ f) -
      evalDerivTorusReal n m α hα f = evalDerivTorusReal n m α hα (truncSobolevReal n m ρ f - f) :=
    (map_sub (evalDerivTorusRealCLM n m α hα) _ _).symm
  rw [hlin]; refine (ContinuousMap.norm_le _ (by positivity)).2 fun x ↦ ?_
  rw [evalDerivTorusReal_def]
  refine (Complex.abs_re_le_norm _).trans ((ContinuousMap.norm_coe_le_norm _ x).trans ?_)
  rw [evalDerivTorusComplex_def]
  let g : TorusSobolev n m := (truncSobolevReal n m ρ f - f : TorusSobolevReal n m)
  have hnorm_sum := (summable_derivFactor_mul_coeff α hα g).congr fun a ↦
    (show ‖(derivFactor α a * g.coeff a) • UnitAddTorus.mFourier a‖ =
      ‖derivFactor α a * g.coeff a‖ by rw [norm_smul, UnitAddTorus.mFourier_norm, mul_one]).symm
  refine (norm_tsum_le_tsum_norm hnorm_sum).trans ?_
  let w : (Fin n → ℤ) → ℝ := fun a ↦ if a ∈ modeBoxInt n ρ then 0 else ‖derivFactor α a‖
  let tail : (Fin n → ℤ) → ℝ := fun a ↦
    if a ∈ modeBoxInt n ρ then 0 else (sobolevWeight n (m - multiIndexOrder α) a)⁻¹
  have hcs := weighted_cs_bound (w := w) (g := tail)
    (by positivity : (0 : ℝ) ≤ (2 * Real.pi) ^ multiIndexOrder α)
    (fun a ↦ by dsimp only [w]; split_ifs <;> positivity)
    (summable_tail_inv_sobolevWeight (by omega : n < 2 * (m - multiIndexOrder α)) ρ) (fun a ↦ by
      by_cases ha : a ∈ modeBoxInt n ρ
      · simp only [w, tail, ha, ↓reduceIte, zero_div, zero_pow two_ne_zero, mul_zero, le_rfl]
      · simp only [w, tail, ha, ↓reduceIte]
        exact norm_derivFactor_div_sqrt_weight_sq α (by omega) a) (f : TorusSobolev n m)
  have hrew : (∑' a : Fin n → ℤ, ‖(derivFactor α a * g.coeff a) • UnitAddTorus.mFourier a‖) =
      ∑' a : Fin n → ℤ, w a * ‖(f : TorusSobolev n m).coeff a‖ := tsum_congr fun a ↦ by
    rw [norm_smul, UnitAddTorus.mFourier_norm, mul_one, norm_mul]
    have hg : g.coeff a = (if a ∈ modeBoxInt n ρ then (f : TorusSobolev n m).coeff a else 0) -
        (f : TorusSobolev n m).coeff a := rfl
    rw [hg]; by_cases ha : a ∈ modeBoxInt n ρ
    · simp only [w, ha, ↓reduceIte, sub_self, norm_zero, mul_zero, zero_mul]
    · simp only [w, ha, ↓reduceIte, zero_sub, norm_neg]
  rw [hrew]; exact hcs.2
private theorem tendsto_tail_inv_sobolevWeight {k : ℕ} (hk : n < 2 * k) :
    Tendsto (fun ρ : ℕ ↦ ∑' a : Fin n → ℤ,
        if a ∈ modeBoxInt n ρ then 0 else (sobolevWeight n k a)⁻¹) atTop (𝓝 0) := by
  have hsum := summable_inv_sobolevWeight hk
  have hsplit (ρ : ℕ) : (∑' a : Fin n → ℤ, if a ∈ modeBoxInt n ρ then 0 else
      (sobolevWeight n k a)⁻¹) = (∑' a : Fin n → ℤ, (sobolevWeight n k a)⁻¹) -
      ∑ a ∈ modeBoxInt n ρ, (sobolevWeight n k a)⁻¹ := by
    have h1 : Summable fun a : Fin n → ℤ ↦
        if a ∈ modeBoxInt n ρ then (sobolevWeight n k a)⁻¹ else 0 :=
      summable_of_ne_finset_zero (s := modeBoxInt n ρ) fun a ha ↦ by simp only [ha, ↓reduceIte]
    have hadd : (∑' a : Fin n → ℤ, if a ∈ modeBoxInt n ρ then (sobolevWeight n k a)⁻¹ else 0) +
        (∑' a : Fin n → ℤ, if a ∈ modeBoxInt n ρ then 0 else (sobolevWeight n k a)⁻¹) =
        ∑' a : Fin n → ℤ, (sobolevWeight n k a)⁻¹ := by
      rw [← h1.tsum_add (summable_tail_inv_sobolevWeight hk ρ)]
      exact tsum_congr fun a ↦ by split_ifs <;> simp
    have hfin : (∑' a : Fin n → ℤ, if a ∈ modeBoxInt n ρ then (sobolevWeight n k a)⁻¹ else 0) =
        ∑ a ∈ modeBoxInt n ρ, (sobolevWeight n k a)⁻¹ := by
      rw [tsum_eq_sum (s := modeBoxInt n ρ) fun a ha ↦ by simp only [ha, ↓reduceIte]]
      exact Finset.sum_congr rfl fun a ha ↦ by simp only [ha, ↓reduceIte]
    linarith
  simp_rw [hsplit]
  have hbox : Tendsto (fun ρ : ℕ ↦ ∑ a ∈ modeBoxInt n ρ, (sobolevWeight n k a)⁻¹)
      atTop (𝓝 (∑' a : Fin n → ℤ, (sobolevWeight n k a)⁻¹)) :=
    hsum.hasSum.comp (tendsto_atTop_atTop.2 fun S ↦
      ⟨S.sup fun a ↦ Finset.univ.sup fun i : Fin n ↦ (a i).natAbs, fun ρ hρ a ha ↦
        mem_modeBoxInt_iff.2 fun i ↦
          (Finset.le_sup (f := fun j : Fin n ↦ (a j).natAbs) (Finset.mem_univ i)).trans
            ((Finset.le_sup (f := fun b ↦ Finset.univ.sup fun j : Fin n ↦ (b j).natAbs) ha).trans
              hρ)⟩)
  simpa only [sub_self] using
    (tendsto_const_nhds (x := ∑' a : Fin n → ℤ, (sobolevWeight n k a)⁻¹)).sub hbox
/-- Uniform convergence of truncated derivatives `D^α (truncSobolevReal n m ρ f) → D^α f` in
`C(Tⁿ, ℝ)` over the Sobolev unit ball `sobolevBallReal n m`. -/
theorem uniform_tendsto_evalDerivTorusReal_trunc (α : Fin n → ℕ)
    (hα : n + 2 * multiIndexOrder α < 2 * m) :
    ∀ ε > 0, ∃ ρ₀ : ℕ, ∀ ρ ≥ ρ₀, ∀ f ∈ sobolevBallReal n m,
      ‖evalDerivTorusReal n m α hα (truncSobolevReal n m ρ f) -
        evalDerivTorusReal n m α hα f‖ < ε := by
  have htend : Tendsto (fun ρ : ℕ ↦ (2 * Real.pi) ^ multiIndexOrder α * Real.sqrt (∑' a : Fin n → ℤ,
      if a ∈ modeBoxInt n ρ then 0 else (sobolevWeight n (m - multiIndexOrder α) a)⁻¹))
      atTop (𝓝 0) := by
    have h0 := (Real.continuous_sqrt.tendsto 0).comp
      (tendsto_tail_inv_sobolevWeight (by omega : n < 2 * (m - multiIndexOrder α)))
    simpa [Real.sqrt_zero] using h0.const_mul ((2 * Real.pi) ^ multiIndexOrder α)
  intro ε hε; obtain ⟨ρ₀, hρ₀⟩ := (Metric.tendsto_atTop.1 htend) ε hε
  refine ⟨ρ₀, fun ρ hρ f hf ↦ ?_⟩
  have hsmall := hρ₀ ρ hρ
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hsmall
  exact (norm_evalDerivTorusReal_trunc_sub_le n m ρ α hα f).trans_lt
    (lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (mem_sobolevBallReal_iff.1 hf)) hsmall)
/-- Supremum-norm formulation of uniform convergence of truncated derivatives on
`sobolevBallReal n m`. -/
theorem tendsto_iSup_evalDerivTorusReal_trunc (α : Fin n → ℕ)
    (hα : n + 2 * multiIndexOrder α < 2 * m) :
    Tendsto (fun ρ : ℕ ↦ ⨆ f : sobolevBallReal n m,
        ‖evalDerivTorusReal n m α hα (truncSobolevReal n m ρ f.1) -
          evalDerivTorusReal n m α hα f.1‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨ρ₀, hρ₀⟩ := uniform_tendsto_evalDerivTorusReal_trunc α hα (ε / 2) (half_pos hε)
  refine ⟨ρ₀, fun ρ hρ ↦ ?_⟩
  have : Nonempty (sobolevBallReal n m) := ⟨⟨0, by simp⟩⟩
  have hnn : 0 ≤ ⨆ f : sobolevBallReal n m,
      ‖evalDerivTorusReal n m α hα (truncSobolevReal n m ρ f.1) -
        evalDerivTorusReal n m α hα f.1‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  have hle := ciSup_le fun f : sobolevBallReal n m ↦ (hρ₀ ρ hρ f.1 f.2).le
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]; linarith
private def reContMap (g : C(UnitAddTorus (Fin n), ℂ)) : C(UnitAddTorus (Fin n), ℝ) :=
  ⟨fun x ↦ (g x).re, Complex.continuous_re.comp g.continuous⟩
private def imContMap (g : C(UnitAddTorus (Fin n), ℂ)) : C(UnitAddTorus (Fin n), ℝ) :=
  ⟨fun x ↦ (g x).im, Complex.continuous_im.comp g.continuous⟩
/-- Canonical embedding `C(Tⁿ, ℝ) →+* C(Tⁿ, ℂ)` via `Complex.ofReal`. -/
def ofRealContRingHom (n : ℕ) :
    C(UnitAddTorus (Fin n), ℝ) →+* C(UnitAddTorus (Fin n), ℂ) where
  toFun g := ⟨fun x ↦ (g x : ℂ), Complex.continuous_ofReal.comp g.continuous⟩
  map_one' := by ext x; simp
  map_mul' _ _ := by ext x; simp
  map_zero' := by ext x; simp
  map_add' _ _ := by ext x; simp
@[simp] theorem ofRealContRingHom_apply (g : C(UnitAddTorus (Fin n), ℝ))
    (x : UnitAddTorus (Fin n)) : ofRealContRingHom n g x = (g x : ℂ) := by rfl
/-- Complexification `L_ℂ : C(Tⁿ, ℂ) →L[ℂ] ℂ` of `L : StrongDual ℝ C(Tⁿ, ℝ)`. -/
def complexifyFunctional (L : StrongDual ℝ C(UnitAddTorus (Fin n), ℝ)) :
    C(UnitAddTorus (Fin n), ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun g ↦ (L (reContMap g) : ℂ) + Complex.I * (L (imContMap g) : ℂ)
      map_add' := fun g₁ g₂ ↦ by
        have hre : reContMap (g₁ + g₂) = reContMap g₁ + reContMap g₂ := by ext x; rfl
        have him : imContMap (g₁ + g₂) = imContMap g₁ + imContMap g₂ := by ext x; rfl
        rw [hre, him, map_add, map_add]; push_cast; ring
      map_smul' := fun z g ↦ by
        have hre : reContMap (z • g) = z.re • reContMap g - z.im • imContMap g := by
          ext x; simp [reContMap, imContMap, Complex.mul_re]
        have him : imContMap (z • g) = z.re • imContMap g + z.im • reContMap g := by
          ext x; simp [reContMap, imContMap, Complex.mul_im]
        rw [hre, him, map_sub, map_add, map_smul, map_smul, map_smul, map_smul, RingHom.id_apply]
        simp only [smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul]
        conv_rhs => rw [(Complex.re_add_im z).symm]
        linear_combination -(z.im : ℂ) * (L (imContMap g) : ℂ) * Complex.I_sq }
    (2 * ‖L‖) fun g ↦ by
      have hre : ‖reContMap g‖ ≤ ‖g‖ := (ContinuousMap.norm_le _ (norm_nonneg g)).2 fun x ↦
        (Complex.abs_re_le_norm (g x)).trans (ContinuousMap.norm_coe_le_norm g x)
      have him : ‖imContMap g‖ ≤ ‖g‖ := (ContinuousMap.norm_le _ (norm_nonneg g)).2 fun x ↦
        (Complex.abs_im_le_norm (g x)).trans (ContinuousMap.norm_coe_le_norm g x)
      exact ((norm_add_le _ _).trans_eq (by
        rw [Complex.norm_real, norm_mul, Complex.norm_I, one_mul, Complex.norm_real])).trans
        ((add_le_add ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left hre (norm_nonneg L)))
          ((L.le_opNorm _).trans (mul_le_mul_of_nonneg_left him (norm_nonneg L)))).trans_eq
          (by ring))
theorem complexifyFunctional_def (L : StrongDual ℝ C(UnitAddTorus (Fin n), ℝ))
    (g : C(UnitAddTorus (Fin n), ℂ)) :
    complexifyFunctional L g =
      (L ⟨fun x ↦ (g x).re, Complex.continuous_re.comp g.continuous⟩ : ℂ) +
        Complex.I * (L ⟨fun x ↦ (g x).im, Complex.continuous_im.comp g.continuous⟩ : ℂ) := by rfl
theorem complexifyFunctional_ofReal (L : StrongDual ℝ C(UnitAddTorus (Fin n), ℝ))
    (g : C(UnitAddTorus (Fin n), ℝ)) :
    complexifyFunctional L (ofRealContRingHom n g) = (L g : ℂ) := by
  have hre : reContMap (ofRealContRingHom n g) = g := by ext x; simp [reContMap]
  have him : imContMap (ofRealContRingHom n g) = 0 := by ext x; simp [imContMap]
  change (L (reContMap (ofRealContRingHom n g)) : ℂ) +
    Complex.I * (L (imContMap (ofRealContRingHom n g)) : ℂ) = _
  rw [hre, him, map_zero, Complex.ofReal_zero, mul_zero, add_zero]
/-- Moment `z_a = L(e_a)` of index `a ∈ ℤⁿ` (`\eqref{mlf}`, line 435), where
`e_a(x) = exp(-2πi ⟨a, x⟩) = mFourier (-a) x`. -/
def functionalMoment (L : StrongDual ℝ C(UnitAddTorus (Fin n), ℝ)) (a : Fin n → ℤ) : ℂ :=
  complexifyFunctional L (UnitAddTorus.mFourier (-a))
theorem functionalMoment_def (L : StrongDual ℝ C(UnitAddTorus (Fin n), ℝ)) (a : Fin n → ℤ) :
    functionalMoment L a = complexifyFunctional L (UnitAddTorus.mFourier (-a)) := by rfl
private theorem summable_prod_of_summable_nonneg {ι : Type*} :
    ∀ (d : ℕ) {g : ι → ℝ}, (∀ a, 0 ≤ g a) → Summable g →
      Summable (fun k : Fin d → ι ↦ ∏ j : Fin d, g (k j))
  | 0, _, _, _ => by have : Finite (Fin 0 → ι) := inferInstance; exact Summable.of_finite
  | d + 1, g, hg0, hg => by
      let e : ι × (Fin d → ι) ≃ (Fin (d + 1) → ι) := Fin.consEquiv (fun _ ↦ ι)
      rw [← e.summable_iff]
      refine (hg.mul_of_nonneg (summable_prod_of_summable_nonneg d hg0 hg) hg0
        (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ hg0 _)).congr fun p ↦ ?_
      change g p.1 * ∏ j : Fin d, g (p.2 j) = ∏ j : Fin (d + 1), g (e p j)
      rw [Fin.prod_univ_succ]; simp [e]
private theorem hasSum_pow_mFourier {g : (Fin n → ℤ) → ℂ} (hg : Summable fun a ↦ ‖g a‖) :
    ∀ d : ℕ, HasSum (fun k : Fin d → (Fin n → ℤ) ↦
        (∏ j : Fin d, g (k j)) • UnitAddTorus.mFourier (∑ j : Fin d, k j))
      ((∑' a : Fin n → ℤ, g a • UnitAddTorus.mFourier a) ^ d)
  | 0 => by
      rw [pow_zero, ← show (∏ j : Fin 0, g ((default : Fin 0 → (Fin n → ℤ)) j)) •
        UnitAddTorus.mFourier (∑ j : Fin 0, (default : Fin 0 → (Fin n → ℤ)) j) = 1 by
          simp [UnitAddTorus.mFourier_zero]]; exact hasSum_unique _
  | d + 1 => by
      have h1norm : Summable fun a : Fin n → ℤ ↦ ‖g a • UnitAddTorus.mFourier a‖ :=
        hg.congr fun a ↦ by rw [norm_smul, UnitAddTorus.mFourier_norm, mul_one]
      have hih_norm : Summable fun k : Fin d → (Fin n → ℤ) ↦
          ‖(∏ j : Fin d, g (k j)) • UnitAddTorus.mFourier (∑ j : Fin d, k j)‖ :=
        (summable_prod_of_summable_nonneg d (fun _ ↦ norm_nonneg _) hg).congr fun k ↦ by
          rw [norm_smul, UnitAddTorus.mFourier_norm, mul_one, norm_prod]
      have hprod := (Summable.of_norm h1norm).hasSum.mul (hasSum_pow_mFourier hg d)
        (Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun _ ↦ norm_mul_le _ _) (h1norm.mul_of_nonneg hih_norm (fun _ ↦ norm_nonneg _)
            (fun _ ↦ norm_nonneg _))))
      let e : (Fin n → ℤ) × (Fin d → (Fin n → ℤ)) ≃ (Fin (d + 1) → (Fin n → ℤ)) :=
        Fin.consEquiv (fun _ ↦ (Fin n → ℤ))
      rw [pow_succ', ← e.hasSum_iff]
      refine hprod.congr_fun fun p ↦ ?_
      change (∏ j : Fin (d + 1), g (e p j)) • UnitAddTorus.mFourier (∑ j : Fin (d + 1), e p j) =
        (g p.1 • UnitAddTorus.mFourier p.1) *
          ((∏ j : Fin d, g (p.2 j)) • UnitAddTorus.mFourier (∑ j : Fin d, p.2 j))
      rw [Fin.prod_univ_succ, Fin.sum_univ_succ]; ext x
      simp only [e, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, ContinuousMap.mul_apply,
        ContinuousMap.smul_apply, smul_eq_mul, UnitAddTorus.mFourier_add]; ring
/-- **Monomial expansion `\eqref{mlf}` (lines 429–436)**: for `n < 2 * m`, `d : ℕ`, and
`f ∈ TorusSobolevReal n m`,
`(L(f^d) : ℂ) = ∑'_{a_1,…,a_d} c_{a_1} ⋯ c_{a_d} z_{-(a_1+⋯+a_d)}` where `z_a = L(e_a)`. -/
theorem monomial_functional_tsum (L : StrongDual ℝ C(UnitAddTorus (Fin n), ℝ))
    (hm : n < 2 * m) (d : ℕ) (f : TorusSobolevReal n m) :
    (L ((evalDerivTorusReal n m 0 (by simpa using hm) f) ^ d) : ℂ) =
      ∑' k : Fin d → (Fin n → ℤ),
        (∏ j : Fin d, (f : TorusSobolev n m).coeff (k j)) *
          functionalMoment L (-(∑ j : Fin d, k j)) := by
  have h0 : n + 2 * multiIndexOrder (0 : Fin n → ℕ) < 2 * m := by simpa using hm
  have hcoeff : Summable fun a : Fin n → ℤ ↦ ‖(f : TorusSobolev n m).coeff a‖ := by
    simpa [derivFactor_zero] using summable_derivFactor_mul_coeff 0 h0 (f : TorusSobolev n m)
  have hreal_pow : ofRealContRingHom n ((evalDerivTorusReal n m 0 h0 f) ^ d) =
      (∑' a : Fin n → ℤ, (f : TorusSobolev n m).coeff a • UnitAddTorus.mFourier a) ^ d := by
    rw [map_pow]; congr 1; ext x
    rw [ofRealContRingHom_apply, ofReal_evalDerivTorusReal, evalDerivTorusComplex_def]
    congr 1; exact tsum_congr fun a ↦ by rw [derivFactor_zero, one_mul]
  rw [← complexifyFunctional_ofReal L, hreal_pow,
    ← ((complexifyFunctional L).hasSum (hasSum_pow_mFourier hcoeff d)).tsum_eq]
  exact tsum_congr fun k ↦ by rw [map_smul, smul_eq_mul, functionalMoment_def, neg_neg]
private abbrev TorusFuncPoly (n : ℕ) :=
  AddMonoidAlgebra C(UnitAddTorus (Fin n), ℂ) (Multiset (Fin n → ℤ))
private def derivLinForm (n ρ : ℕ) (α : Fin n → ℕ) : TorusFuncPoly n :=
  ∑ v ∈ modeBoxInt n ρ, AddMonoidAlgebra.single ({v} : Multiset (Fin n → ℤ))
    (derivFactor α v • UnitAddTorus.mFourier v)
private def evalTorusFuncPoly (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2) :
    TorusFuncPoly n →ₐ[C(UnitAddTorus (Fin n), ℂ)] C(UnitAddTorus (Fin n), ℂ) :=
  AddMonoidAlgebra.lift C(UnitAddTorus (Fin n), ℂ) C(UnitAddTorus (Fin n), ℂ)
    (Multiset (Fin n → ℤ))
    { toFun := fun m ↦ ContinuousMap.const _ (fourierMonomial m.toAdd c)
      map_one' := by ext x; simp [toAdd_one]
      map_mul' := fun m₁ m₂ ↦ by ext x; simp [toAdd_mul] }
private theorem evalTorusFuncPoly_single (c : lp (fun _ : Fin n → ℤ ↦ ℂ) 2)
    (a : Multiset (Fin n → ℤ)) (g : C(UnitAddTorus (Fin n), ℂ)) :
    evalTorusFuncPoly c (AddMonoidAlgebra.single a g) = fourierMonomial a c • g := by
  rw [evalTorusFuncPoly, AddMonoidAlgebra.lift_single]; ext x; simp [mul_comm]
private theorem evalTorusFuncPoly_derivLinForm {ρ : ℕ} (α : Fin n → ℕ)
    (hα : n + 2 * multiIndexOrder α < 2 * m) (f : TorusSobolev n m) :
    evalTorusFuncPoly (fourierTransform n m f) (derivLinForm n ρ α) =
      evalDerivTorusComplex n m α hα (truncSobolev n m ρ f) := by
  rw [derivLinForm, map_sum, evalDerivTorusComplex_truncSobolev]
  exact Finset.sum_congr rfl fun v _ ↦ by
    rw [evalTorusFuncPoly_single, fourierMonomial_singleton, fourierTransform_apply, smul_smul,
      mul_comm]
private theorem finsupp_finset_sum_apply {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) (u : α) : (∑ i ∈ s, f i) u = ∑ i ∈ s, f i u :=
  map_sum (Finsupp.applyAddHom u) f s
private theorem exists_mem_support_of_mem_support_sum {ι α M : Type*} [AddCommMonoid M]
    (s : Finset ι) (f : ι → α →₀ M) {u : α} (hu : u ∈ (∑ i ∈ s, f i).support) :
    ∃ i ∈ s, u ∈ (f i).support := by
  rw [Finsupp.mem_support_iff, finsupp_finset_sum_apply] at hu
  obtain ⟨i, hi, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  exact ⟨i, hi, Finsupp.mem_support_iff.2 hne⟩
private theorem norm_pow_sub_pow_le {R : Type*} [NormedCommRing R] [NormOneClass R]
    {x y : R} {M : ℝ} (hM : 0 ≤ M) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) :
    ∀ k : ℕ, ‖x ^ k - y ^ k‖ ≤ (k : ℝ) * M ^ (k - 1) * ‖x - y‖
  | 0 => by simp
  | k + 1 => by
      rw [show x ^ (k + 1) - y ^ (k + 1) = (x - y) * x ^ k + y * (x ^ k - y ^ k) by
        rw [pow_succ', pow_succ']; ring]
      have h1 : ‖(x - y) * x ^ k‖ ≤ M ^ k * ‖x - y‖ := (norm_mul_le _ _).trans
        ((mul_le_mul_of_nonneg_left ((norm_pow_le x k).trans
          (pow_le_pow_left₀ (norm_nonneg x) hx k)) (norm_nonneg _)).trans_eq (mul_comm _ _))
      have h2 : ‖y * (x ^ k - y ^ k)‖ ≤ (k : ℝ) * M ^ k * ‖x - y‖ := by
        cases k with
        | zero => simp
        | succ k' =>
          have ih := norm_pow_sub_pow_le hM hx hy (k' + 1); simp only [Nat.add_sub_cancel] at ih
          exact (norm_mul_le _ _).trans
            ((mul_le_mul hy ih (norm_nonneg _) hM).trans_eq (by rw [pow_succ']; ring))
      refine (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq ?_)
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]; ring
private theorem norm_prod_sub_prod_le {ι R : Type*} [NormedCommRing R] [NormOneClass R]
    (S : Finset ι) {a b : ι → R} {B : ℝ} (hB : 1 ≤ B)
    (ha : ∀ i ∈ S, ‖a i‖ ≤ B) (hb : ∀ i ∈ S, ‖b i‖ ≤ B) :
    ‖∏ i ∈ S, a i - ∏ i ∈ S, b i‖ ≤ B ^ S.card * ∑ i ∈ S, ‖a i - b i‖ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert i S hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.card_insert_of_notMem hi,
      Finset.sum_insert hi, show a i * ∏ j ∈ S, a j - b i * ∏ j ∈ S, b j =
        (a i - b i) * ∏ j ∈ S, a j + b i * (∏ j ∈ S, a j - ∏ j ∈ S, b j) by ring]
    have hB0 : 0 ≤ B := zero_le_one.trans hB
    have hprod_a : ‖∏ j ∈ S, a j‖ ≤ B ^ S.card := (Finset.norm_prod_le S a).trans (by
      calc ∏ j ∈ S, ‖a j‖ ≤ ∏ _j ∈ S, B := by
            gcongr with j hj; exact ha j (Finset.mem_insert_of_mem hj)
        _ = B ^ S.card := by simp)
    have h1 : ‖(a i - b i) * ∏ j ∈ S, a j‖ ≤ B ^ (S.card + 1) * ‖a i - b i‖ :=
      (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left
        (hprod_a.trans (by rw [pow_succ]; exact le_mul_of_one_le_right (pow_nonneg hB0 _) hB))
        (norm_nonneg _)).trans_eq (mul_comm _ _))
    have h2 : ‖b i * (∏ j ∈ S, a j - ∏ j ∈ S, b j)‖ ≤ B ^ (S.card + 1) * ∑ j ∈ S, ‖a j - b j‖ :=
      (norm_mul_le _ _).trans ((mul_le_mul (hb i (Finset.mem_insert_self i S))
        (ih (fun j hj ↦ ha j (Finset.mem_insert_of_mem hj))
          (fun j hj ↦ hb j (Finset.mem_insert_of_mem hj))) (norm_nonneg _) hB0).trans_eq
        (by rw [pow_succ']; ring))
    exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by rw [mul_add]))
private theorem exists_lipschitz_mvPolynomial_eval {R : Type*} [NormedCommRing R] [NormOneClass R]
    (P : MvPolynomial (Fin (l + 1)) R) (M : ℝ) (hM : 1 ≤ M) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ u v : Fin (l + 1) → R, (∀ j, ‖u j‖ ≤ M) → (∀ j, ‖v j‖ ≤ M) →
      ‖MvPolynomial.eval u P - MvPolynomial.eval v P‖ ≤ K * ∑ j : Fin (l + 1), ‖u j - v j‖ := by
  have hM0 : 0 ≤ M := zero_le_one.trans hM
  let K : ℝ := ∑ s ∈ P.support, ‖P.coeff s‖ * (M ^ (s.sum fun _ e ↦ e)) ^ (l + 1) *
    ((s.sum fun _ e ↦ e : ℕ) : ℝ) * M ^ (s.sum fun _ e ↦ e)
  refine ⟨K, Finset.sum_nonneg fun _ _ ↦ by positivity, fun u v hu hv ↦ ?_⟩
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', ← Finset.sum_sub_distrib, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  set d := s.sum fun _ e ↦ e
  have hsd (j : Fin (l + 1)) : s j ≤ d := by
    rw [show d = ∑ i : Fin (l + 1), s i from Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
  have hpow (w : Fin (l + 1) → R) (hw : ∀ j, ‖w j‖ ≤ M) (j : Fin (l + 1)) : ‖w j ^ s j‖ ≤ M ^ d :=
    (norm_pow_le (w j) (s j)).trans
      ((pow_le_pow_left₀ (norm_nonneg _) (hw j) (s j)).trans (pow_le_pow_right₀ hM (hsd j)))
  have hprod := norm_prod_sub_prod_le (Finset.univ : Finset (Fin (l + 1))) (one_le_pow₀ hM)
    (fun j _ ↦ hpow u hu j) (fun j _ ↦ hpow v hv j)
  simp only [Finset.card_univ, Fintype.card_fin] at hprod
  have hsum_pow : ∑ j : Fin (l + 1), ‖u j ^ s j - v j ^ s j‖ ≤
      ((d : ℝ) * M ^ d) * ∑ j : Fin (l + 1), ‖u j - v j‖ := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ (norm_pow_sub_pow_le hM0 (hu j) (hv j) (s j)).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul (Nat.cast_le.2 (hsd j))
        (pow_le_pow_right₀ hM ((Nat.sub_le _ _).trans (hsd j))) (by positivity) (Nat.cast_nonneg d))
        (norm_nonneg _))
  rw [← mul_sub]
  exact (norm_mul_le _ _).trans
    ((mul_le_mul_of_nonneg_left (hprod.trans (mul_le_mul_of_nonneg_left hsum_pow (by positivity)))
      (norm_nonneg _)).trans_eq (by ring))

section AlgTruncPoly
variable (L : StrongDual ℝ C(UnitAddTorus (Fin n), ℝ))
  (P : MvPolynomial (Fin (l + 1)) C(UnitAddTorus (Fin n), ℝ)) (a : Fin l → Fin n → ℕ)
/-- Raw (pre-symmetrized) Fourier polynomial representing
`L(P(f_ρ, D^{a_1} f_ρ, ..., D^{a_l} f_ρ))`. -/
def algTruncPolyRaw (ρ : ℕ) : SobolevPoly n :=
  let Q : TorusFuncPoly n :=
    MvPolynomial.eval₂ (AddMonoidAlgebra.singleZeroRingHom.comp (ofRealContRingHom n))
      (fun j ↦ derivLinForm n ρ (augMultiIndex a j)) P
  Q.coeff.mapRange (complexifyFunctional L) (map_zero _)
/-- Hermitian Fourier polynomial `q_ρ ∈ SobolevPoly n` representing the harmonically truncated
algebraic Sobolev objective on `fourierEllipsoidReal n m`. -/
def algTruncPoly (ρ : ℕ) : SobolevPoly n :=
  ((2 : ℂ)⁻¹) • (algTruncPolyRaw L P a ρ + polyStar (algTruncPolyRaw L P a ρ))
theorem algTruncPoly_def (ρ : ℕ) :
    algTruncPoly L P a ρ =
      ((2 : ℂ)⁻¹) • (algTruncPolyRaw L P a ρ + polyStar (algTruncPolyRaw L P a ρ)) := by rfl
/-- `algTruncPoly L P a ρ` is always Hermitian (`polyStar q = q`). -/
theorem isHermitianPoly_algTruncPoly (ρ : ℕ) : IsHermitianPoly (algTruncPoly L P a ρ) := by
  rw [isHermitianPoly_iff, algTruncPoly_def, polyStar_smul, polyStar_add, polyStar_polyStar,
    add_comm, map_inv₀, map_ofNat]
private theorem support_algTruncPolyRaw_subset (ρ : ℕ) :
    ∀ u ∈ (algTruncPolyRaw L P a ρ).support,
      algebraicDegree u ≤ P.totalDegree ∧ harmonicDegree u ≤ ρ := by
  classical
  let Q : TorusFuncPoly n :=
    MvPolynomial.eval₂ (AddMonoidAlgebra.singleZeroRingHom.comp (ofRealContRingHom n))
      (fun j ↦ derivLinForm n ρ (augMultiIndex a j)) P
  have hsingle {m₀ : Multiset (Fin n → ℤ)} {g : C(UnitAddTorus (Fin n), ℂ)} {u : Multiset _}
      (hu : u ∈ (AddMonoidAlgebra.single m₀ g).coeff.support) : u = m₀ := by
    rw [AddMonoidAlgebra.coeff_single] at hu
    exact Finset.mem_singleton.1 (Finsupp.support_single_subset hu)
  have hdeg_mul : ∀ {p q : TorusFuncPoly n} {d₁ d₂ : ℕ},
      (∀ u ∈ p.coeff.support, algebraicDegree u ≤ d₁ ∧ harmonicDegree u ≤ ρ) →
      (∀ u ∈ q.coeff.support, algebraicDegree u ≤ d₂ ∧ harmonicDegree u ≤ ρ) →
      ∀ u ∈ (p * q).coeff.support, algebraicDegree u ≤ d₁ + d₂ ∧ harmonicDegree u ≤ ρ := by
    intro p q d₁ d₂ hp hq u hu
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul, Finsupp.sum] at hu
    obtain ⟨u₁, hu₁, hne1⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
    rw [Finsupp.sum] at hne1; obtain ⟨u₂, hu₂, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne1
    have heq : u₁ + u₂ = u := by by_contra hne; exact hne2 (ite_eq_right hne)
    subst heq
    exact ⟨by rw [algebraicDegree_add]; exact Nat.add_le_add (hp u₁ hu₁).1 (hq u₂ hu₂).1,
      by rw [harmonicDegree_add]; exact max_le (hp u₁ hu₁).2 (hq u₂ hu₂).2⟩
  have hdeg_zero (g : C(UnitAddTorus (Fin n), ℂ)) :
      ∀ u ∈ (AddMonoidAlgebra.single (0 : Multiset (Fin n → ℤ)) g).coeff.support,
        algebraicDegree u ≤ 0 ∧ harmonicDegree u ≤ ρ := fun u hu ↦ by
    rcases hsingle hu with rfl; simp
  have hdeg_one : ∀ u ∈ (1 : TorusFuncPoly n).coeff.support,
      algebraicDegree u ≤ 0 ∧ harmonicDegree u ≤ ρ := hdeg_zero 1
  have hdeg_pow : ∀ {p : TorusFuncPoly n} {d : ℕ} (k : ℕ),
      (∀ u ∈ p.coeff.support, algebraicDegree u ≤ d ∧ harmonicDegree u ≤ ρ) →
      ∀ u ∈ (p ^ k).coeff.support, algebraicDegree u ≤ k * d ∧ harmonicDegree u ≤ ρ := by
    intro p d k hp; induction k with
    | zero => rw [pow_zero, zero_mul]; exact hdeg_one
    | succ k ih =>
      rw [pow_succ']; intro u hu; have h := hdeg_mul hp ih u hu; exact ⟨by linarith, h.2⟩
  have hlin (j : Fin (l + 1)) : ∀ u ∈ (derivLinForm n ρ (augMultiIndex a j)).coeff.support,
      algebraicDegree u ≤ 1 ∧ harmonicDegree u ≤ ρ := fun u hu ↦ by
    rw [derivLinForm, AddMonoidAlgebra.coeff_sum] at hu
    obtain ⟨v, hv, huv⟩ := exists_mem_support_of_mem_support_sum _ _ hu
    rcases hsingle huv with rfl; refine ⟨by simp, harmonicDegree_le_iff.2 fun w hw i ↦ ?_⟩
    rw [Multiset.mem_singleton.1 hw]; exact mem_modeBoxInt_iff.1 hv i
  have hQ_eq : Q = ∑ s ∈ P.support,
      AddMonoidAlgebra.single (0 : Multiset (Fin n → ℤ)) (ofRealContRingHom n (P.coeff s)) *
        ∏ j : Fin (l + 1), derivLinForm n ρ (augMultiIndex a j) ^ s j := by
    change MvPolynomial.eval₂ (AddMonoidAlgebra.singleZeroRingHom.comp (ofRealContRingHom n))
      (fun j ↦ derivLinForm n ρ (augMultiIndex a j)) P = _; rw [MvPolynomial.eval₂_eq']; rfl
  intro u hu
  have huQ : u ∈ Q.coeff.support := Finsupp.mem_support_iff.2 fun h0 ↦
    Finsupp.mem_support_iff.1 hu (by simp [algTruncPolyRaw, Q, h0])
  rw [hQ_eq, AddMonoidAlgebra.coeff_sum] at huQ
  obtain ⟨s, hs, hus⟩ := exists_mem_support_of_mem_support_sum _ _ huQ
  have hprod : ∀ (S : Finset (Fin (l + 1))),
      ∀ w ∈ (∏ j ∈ S, derivLinForm n ρ (augMultiIndex a j) ^ s j).coeff.support,
        algebraicDegree w ≤ ∑ j ∈ S, s j ∧ harmonicDegree w ≤ ρ := by
    intro S; induction S using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty]; exact hdeg_one
    | insert j S hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj]
      exact hdeg_mul (by simpa using hdeg_pow (s j) (hlin j)) ih
  have hm := hdeg_mul (hdeg_zero (ofRealContRingHom n (P.coeff s))) (hprod Finset.univ) u hus
  refine ⟨hm.1.trans ?_, hm.2⟩
  rw [zero_add, ← Finsupp.sum_fintype s (fun _ e ↦ e) (fun _ ↦ rfl)]
  exact Finset.le_sup (f := fun t : Fin (l + 1) →₀ ℕ ↦ t.sum fun _ e ↦ e) hs
/-- Algebraic degree bound: `(algTruncPoly L P a ρ).algebraicDegree ≤ P.totalDegree`. -/
theorem algebraicDegree_algTruncPoly_le (ρ : ℕ) :
    (algTruncPoly L P a ρ).algebraicDegree ≤ P.totalDegree := by
  have hraw : (algTruncPolyRaw L P a ρ).algebraicDegree ≤ P.totalDegree :=
    SobolevPoly.algebraicDegree_le_iff.2 fun u hu ↦ (support_algTruncPolyRaw_subset L P a ρ u hu).1
  rw [algTruncPoly_def]
  exact (SobolevPoly.algebraicDegree_smul_le _ _).trans
    ((SobolevPoly.algebraicDegree_add_le _ _).trans
      (max_le hraw (by rwa [algebraicDegree_polyStar])))
/-- Harmonic degree bound: `(algTruncPoly L P a ρ).harmonicDegree ≤ ρ`. -/
theorem harmonicDegree_algTruncPoly_le (ρ : ℕ) : (algTruncPoly L P a ρ).harmonicDegree ≤ ρ := by
  have hraw : (algTruncPolyRaw L P a ρ).harmonicDegree ≤ ρ :=
    SobolevPoly.harmonicDegree_le_iff.2 fun u hu ↦ (support_algTruncPolyRaw_subset L P a ρ u hu).2
  rw [algTruncPoly_def]
  exact (SobolevPoly.harmonicDegree_smul_le _ _).trans
    ((SobolevPoly.harmonicDegree_add_le _ _).trans
      (max_le hraw (by rwa [harmonicDegree_polyStar])))
private theorem evalFourierPoly_algTruncPolyRaw (hm : n + 2 * maxDerivOrder a < 2 * m) (ρ : ℕ)
    (f : TorusSobolevReal n m) :
    evalFourierPoly (algTruncPolyRaw L P a ρ) (fourierTransform n m (f : TorusSobolev n m)) =
      (algSobolevObj L P a hm (truncSobolevReal n m ρ f) : ℂ) := by
  let Q : TorusFuncPoly n :=
    MvPolynomial.eval₂ (AddMonoidAlgebra.singleZeroRingHom.comp (ofRealContRingHom n))
      (fun j ↦ derivLinForm n ρ (augMultiIndex a j)) P
  have heval : evalTorusFuncPoly (fourierTransform n m (f : TorusSobolev n m)) Q =
      ofRealContRingHom n (algSobolevEval P a hm (truncSobolevReal n m ρ f)) := by
    have hcomp := MvPolynomial.hom_eval₂ P
      (AddMonoidAlgebra.singleZeroRingHom.comp (ofRealContRingHom n))
      (evalTorusFuncPoly (fourierTransform n m (f : TorusSobolev n m))).toRingHom
      (fun j ↦ derivLinForm n ρ (augMultiIndex a j))
    have hring : (evalTorusFuncPoly (fourierTransform n m (f : TorusSobolev n m))).toRingHom.comp
        (AddMonoidAlgebra.singleZeroRingHom.comp (ofRealContRingHom n)) = ofRealContRingHom n := by
      ext g x; change (evalTorusFuncPoly (fourierTransform n m (f : TorusSobolev n m))
        (AddMonoidAlgebra.single 0 (ofRealContRingHom n g))) x = _
      rw [evalTorusFuncPoly_single, fourierMonomial_zero, one_smul]
    have hcomp2 := MvPolynomial.hom_eval₂ P (RingHom.id C(UnitAddTorus (Fin n), ℝ))
      (ofRealContRingHom n) (derivTuple a hm (truncSobolevReal n m ρ f))
    rw [RingHom.comp_id] at hcomp2
    change (evalTorusFuncPoly (fourierTransform n m (f : TorusSobolev n m))).toRingHom Q = _
    rw [hcomp, hring, algSobolevEval_def, MvPolynomial.eval, MvPolynomial.coe_eval₂Hom, hcomp2]
    refine MvPolynomial.eval₂_congr (ofRealContRingHom n) _ _ fun {j _} _ _ ↦ ?_
    change evalTorusFuncPoly (fourierTransform n m (f : TorusSobolev n m))
        (derivLinForm n ρ (augMultiIndex a j)) =
      ofRealContRingHom n (derivTuple a hm (truncSobolevReal n m ρ f) j)
    rw [evalTorusFuncPoly_derivLinForm _ (augMultiIndex_supercritical a hm j)]; ext x
    rw [ofRealContRingHom_apply, derivTuple_def, ofReal_evalDerivTorusReal, coe_truncSobolevReal]
  rw [algSobolevObj_def, ← complexifyFunctional_ofReal L, ← heval]
  have hmap_sum : Q.coeff.mapRange (complexifyFunctional L) (map_zero _) =
      ∑ u ∈ Q.coeff.support, Finsupp.single u (complexifyFunctional L (Q.coeff u)) := by
    ext u; rw [Finsupp.mapRange_apply, finsupp_finset_sum_apply]; simp only [Finsupp.single_apply]
    by_cases hu : u ∈ Q.coeff.support
    · rw [Finset.sum_eq_single u (fun _ _ hbu ↦ ite_eq_right hbu) (fun h ↦ absurd hu h),
        ite_eq_left rfl]
    · rw [Finset.sum_eq_zero fun b hb ↦ ite_eq_right (fun h : b = u ↦ hu (h ▸ hb)),
        Finsupp.notMem_support_iff.1 hu, map_zero]
  change evalFourierPoly (Q.coeff.mapRange (complexifyFunctional L) (map_zero _))
      (fourierTransform n m (f : TorusSobolev n m)) = _
  rw [hmap_sum, evalFourierPoly_sum]
  conv_rhs => rw [(AddMonoidAlgebra.sum_coeff_single Q).symm, Finsupp.sum, map_sum, map_sum]
  exact Finset.sum_congr rfl fun u _ ↦ by
    rw [evalFourierPoly_single, evalTorusFuncPoly_single, map_smul, smul_eq_mul, mul_comm]
/-- Exact evaluation identity for `algTruncPoly` on `fourierTransformReal n m f`. -/
theorem evalRealPoly_algTruncPoly_fourierTransformReal (hm : n + 2 * maxDerivOrder a < 2 * m)
    (ρ : ℕ) (f : TorusSobolevReal n m) :
    evalRealPoly (algTruncPoly L P a ρ) (fourierTransformReal n m f) =
      algSobolevObj L P a hm (truncSobolevReal n m ρ f) := by
  rw [evalRealPoly_def, algTruncPoly_def, evalFourierPoly_smul, evalFourierPoly_add,
    evalFourierPoly_polyStar, coe_fourierTransformReal,
    evalFourierPoly_algTruncPolyRaw L P a hm ρ f, Complex.conj_ofReal]
  have h2 : (2 : ℂ)⁻¹ * ((algSobolevObj L P a hm (truncSobolevReal n m ρ f) : ℂ) +
      (algSobolevObj L P a hm (truncSobolevReal n m ρ f) : ℂ)) =
      (algSobolevObj L P a hm (truncSobolevReal n m ρ f) : ℂ) := by ring
  rw [h2, Complex.ofReal_re]
/-- Exact evaluation identity for `algTruncPoly` on `c ∈ fourierEllipsoidReal n m`. -/
theorem evalRealPoly_algTruncPoly (hm : n + 2 * maxDerivOrder a < 2 * m) (ρ : ℕ) {c : LpReal n}
    (hc : c ∈ fourierEllipsoidReal n m) :
    evalRealPoly (algTruncPoly L P a ρ) c =
      algSobolevObj L P a hm (invFourierEllipsoidReal n m (truncModeLpReal n ρ c)) := by
  rw [invFourierEllipsoidReal_truncModeLpReal hc,
    ← evalRealPoly_algTruncPoly_fourierTransformReal L P a hm ρ (invFourierEllipsoidReal n m c),
    fourierTransformReal_invFourierEllipsoidReal hc]
/-- Algebraic Fourier POP objective `c ↦ algSobolevObj L P a hm (invFourierEllipsoidReal n m c)`
on `LpReal n` (restricted to `fourierEllipsoidReal n m`). -/
def algFourierObj (hm : n + 2 * maxDerivOrder a < 2 * m) (c : LpReal n) : ℝ :=
  algSobolevObj L P a hm (invFourierEllipsoidReal n m c)
theorem algFourierObj_def (hm : n + 2 * maxDerivOrder a < 2 * m) (c : LpReal n) :
    algFourierObj L P a hm c = algSobolevObj L P a hm (invFourierEllipsoidReal n m c) := by rfl
theorem algFourierObj_fourierTransformReal (hm : n + 2 * maxDerivOrder a < 2 * m)
    {f : TorusSobolevReal n m} (hf : f ∈ sobolevBallReal n m) :
    algFourierObj L P a hm (fourierTransformReal n m f) = algSobolevObj L P a hm f := by
  rw [algFourierObj_def, invFourierEllipsoidReal_fourierTransformReal hf]
/-- **Uniform convergence of the truncated algebraic Fourier polynomial** `algTruncPoly L P a ρ`
to `algFourierObj L P a hm` on the real Fourier ellipsoid `fourierEllipsoidReal n m`. -/
theorem uniform_tendsto_algTruncPoly (hm : n + 2 * maxDerivOrder a < 2 * m) :
    ∀ ε > 0, ∃ ρ₀ : ℕ, ∀ ρ ≥ ρ₀, ∀ c ∈ fourierEllipsoidReal n m,
      |evalRealPoly (algTruncPoly L P a ρ) c - algFourierObj L P a hm c| < ε := by
  let M : ℝ := max 1 (derivTupleConst (m := m) a)
  obtain ⟨K, hK0, hK⟩ := exists_lipschitz_mvPolynomial_eval P M (le_max_left 1 _)
  intro ε hε; let C : ℝ := ‖L‖ * K + 1; have hC : 0 < C := by positivity
  have hcoord (j : Fin (l + 1)) : ∃ ρj : ℕ, ∀ ρ ≥ ρj, ∀ f ∈ sobolevBallReal n m,
      ‖derivTuple a hm (truncSobolevReal n m ρ f) j - derivTuple a hm f j‖ <
        ε / (C * ((l + 1 : ℕ) : ℝ)) :=
    uniform_tendsto_evalDerivTorusReal_trunc (augMultiIndex a j)
      (augMultiIndex_supercritical a hm j) (ε / (C * ((l + 1 : ℕ) : ℝ))) (by positivity)
  choose ρj hρj using hcoord; refine ⟨Finset.univ.sup ρj, fun ρ hρ c hc ↦ ?_⟩
  let f := invFourierEllipsoidReal n m c
  have hf := invFourierEllipsoidReal_mem_sobolevBallReal hc
  have hfρ := truncSobolevReal_mem_sobolevBallReal (ρ := ρ) hf
  rw [evalRealPoly_algTruncPoly L P a hm ρ hc, invFourierEllipsoidReal_truncModeLpReal hc,
    algFourierObj_def, algSobolevObj_def, algSobolevObj_def, ← map_sub, ← Real.norm_eq_abs]
  have hbd (g : TorusSobolevReal n m) (hg : g ∈ sobolevBallReal n m) (j : Fin (l + 1)) :
      ‖derivTuple a hm g j‖ ≤ M := (norm_derivTuple_le a hm g j).trans
    ((mul_le_of_le_one_right (derivTupleConst_nonneg a) (mem_sobolevBallReal_iff.1 hg)).trans
      (le_max_right 1 _))
  have hsum_lt : ∑ j : Fin (l + 1),
      ‖derivTuple a hm (truncSobolevReal n m ρ f) j - derivTuple a hm f j‖ < ε / C := by
    refine (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun j _ ↦
      hρj j ρ ((Finset.le_sup (Finset.mem_univ j)).trans hρ) f hf).trans_eq ?_
    have hl1 : ((l + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hl1, hC.ne']
  have h1 := (L.le_opNorm _).trans
    (mul_le_mul_of_nonneg_left (hK _ _ (hbd _ hfρ) (hbd _ hf)) (norm_nonneg L))
  rw [← mul_assoc] at h1
  exact (h1.trans (mul_le_mul_of_nonneg_right (by linarith)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))).trans_lt
      ((mul_lt_mul_of_pos_left hsum_lt hC).trans_eq (mul_div_cancel₀ ε hC.ne'))
/-- `TendstoUniformlyOn` formulation of uniform convergence of `algTruncPoly` on
`fourierEllipsoidReal n m`. -/
theorem tendstoUniformlyOn_algTruncPoly (hm : n + 2 * maxDerivOrder a < 2 * m) :
    TendstoUniformlyOn (fun ρ c ↦ evalRealPoly (algTruncPoly L P a ρ) c)
      (algFourierObj L P a hm) atTop (fourierEllipsoidReal n m) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  obtain ⟨ρ₀, hρ₀⟩ := uniform_tendsto_algTruncPoly L P a hm ε hε
  exact Filter.eventually_atTop.2 ⟨ρ₀, fun ρ hρ c hc ↦ by
    rw [Real.dist_eq, abs_sub_comm]; exact hρ₀ ρ hρ c hc⟩
/-- Continuity of `algFourierObj L P a hm` on `fourierEllipsoidReal n m` in the `ℓ²` topology
(as a uniform limit of the continuous Hermitian polynomials `algTruncPoly L P a ρ`). -/
theorem continuousOn_algFourierObj (hm : n + 2 * maxDerivOrder a < 2 * m) :
    ContinuousOn (algFourierObj L P a hm) (fourierEllipsoidReal n m) :=
  (tendstoUniformlyOn_algTruncPoly L P a hm).continuousOn
    (Eventually.of_forall fun ρ ↦
      (continuous_evalRealPoly (algTruncPoly L P a ρ)).continuousOn).frequently

end AlgTruncPoly

end HarmonicTruncation

/-! ### 4. Erratum Witness for Example 5.2.1 (`m = 0` Pointwise Evaluation) -/

section ZeroOrderErratum
private theorem summable_inv_one_add_natAbs_sq :
    Summable (fun k : ℤ ↦ ((1 + k.natAbs : ℕ) : ℝ)⁻¹ ^ 2) ∧
      ∑' k : ℤ, ((1 + k.natAbs : ℕ) : ℝ)⁻¹ ^ 2 ≤ 3 := by
  have hpos : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ)⁻¹ ^ 2) ∧
      ∑' n : ℕ, ((n + 2 : ℕ) : ℝ)⁻¹ ^ 2 ≤ 1 := by
    have htele : HasSum (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ - ((n + 2 : ℕ) : ℝ)⁻¹) 1 := by
      rw [hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ sub_nonneg.2
        (inv_anti₀ (by positivity) (by exact_mod_cast Nat.le_succ (n + 1))))]
      have hsum (N : ℕ) : ∑ n ∈ Finset.range N, (((n + 1 : ℕ) : ℝ)⁻¹ - ((n + 2 : ℕ) : ℝ)⁻¹) =
          1 - ((N + 1 : ℕ) : ℝ)⁻¹ := by
        induction N with
        | zero => simp
        | succ N ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
      simp_rw [hsum]
      simpa using tendsto_const_nhds.sub (tendsto_inv_atTop_zero.comp
        ((tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)))
    have hle (n : ℕ) : ((n + 2 : ℕ) : ℝ)⁻¹ ^ 2 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ - ((n + 2 : ℕ) : ℝ)⁻¹ := by
      have h1 : (0 : ℝ) < (n + 1 : ℕ) := by positivity
      have h2 : (0 : ℝ) < (n + 2 : ℕ) := by positivity
      rw [inv_sub_inv h1.ne' h2.ne',
        show ((n + 2 : ℕ) : ℝ) - ((n + 1 : ℕ) : ℝ) = 1 by push_cast; ring, sq, ← mul_inv, one_div]
      exact inv_anti₀ (mul_pos h1 h2) (by push_cast; nlinarith)
    have hsum := Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) hle htele.summable
    exact ⟨hsum, (hsum.tsum_le_tsum hle htele.summable).trans_eq htele.tsum_eq⟩
  have h1eq (n : ℕ) : ((1 + ((n + 1 : ℕ) : ℤ).natAbs : ℕ) : ℝ)⁻¹ ^ 2 = ((n + 2 : ℕ) : ℝ)⁻¹ ^ 2 :=
    by rw [Int.natAbs_natCast (n + 1), show 1 + (n + 1) = n + 2 by omega]
  have h2eq (n : ℕ) : ((1 + (-(n + 1 : ℤ)).natAbs : ℕ) : ℝ)⁻¹ ^ 2 = ((n + 2 : ℕ) : ℝ)⁻¹ ^ 2 := by
    rw [show (-(n + 1 : ℤ)).natAbs = n + 1 by omega, show 1 + (n + 1) = n + 2 by omega]
  have h1 : Summable (fun n : ℕ ↦ ((1 + (n : ℤ).natAbs : ℕ) : ℝ)⁻¹ ^ 2) :=
    (summable_nat_add_iff 1).1 (hpos.1.congr fun n ↦ (h1eq n).symm)
  have h2_shift : Summable (fun n : ℕ ↦ ((1 + (-(n + 1 : ℤ)).natAbs : ℕ) : ℝ)⁻¹ ^ 2) :=
    hpos.1.congr fun n ↦ (h2eq n).symm
  refine ⟨summable_int_iff_summable_nat_and_neg.2 ⟨h1, h1.congr fun n ↦ by rw [Int.natAbs_neg]⟩, ?_⟩
  rw [tsum_of_nat_of_neg_add_one h1 h2_shift, h1.tsum_eq_zero_add, tsum_congr h1eq, tsum_congr h2eq,
    show ((1 + ((0 : ℕ) : ℤ).natAbs : ℕ) : ℝ)⁻¹ ^ 2 = 1 by norm_num]
  linarith [hpos.2]
private def zeroOrderHarmonicCoeff (a : Fin 1 → ℤ) : ℂ :=
  (((4 : ℝ)⁻¹ * ((1 + (a 0).natAbs : ℕ) : ℝ)⁻¹ : ℝ) : ℂ)
private theorem zeroOrderHarmonicCoeff_norm_sq (a : Fin 1 → ℤ) :
    ‖zeroOrderHarmonicCoeff a‖ ^ 2 =
      (4 : ℝ)⁻¹ ^ 2 * ((1 + (Equiv.funUnique (Fin 1) ℤ a).natAbs : ℕ) : ℝ)⁻¹ ^ 2 := by
  have he : Equiv.funUnique (Fin 1) ℤ a = a 0 := by simp [Fin.default_eq_zero]
  simp only [zeroOrderHarmonicCoeff, Complex.norm_real, Real.norm_of_nonneg
    (by positivity : (0 : ℝ) ≤ (4 : ℝ)⁻¹ * ((1 + (a 0).natAbs : ℕ) : ℝ)⁻¹), mul_pow, he]
private def zeroOrderHarmonicWitness : TorusSobolevReal 1 0 :=
  have hmem_sum : Summable fun a : Fin 1 → ℤ ↦
      ‖Real.sqrt (sobolevWeight 1 0 a) • zeroOrderHarmonicCoeff a‖ ^ 2 := by
    have heq :
        (fun a : Fin 1 → ℤ ↦ ‖Real.sqrt (sobolevWeight 1 0 a) • zeroOrderHarmonicCoeff a‖ ^ 2) =
        fun a ↦ (4 : ℝ)⁻¹ ^ 2 * ((1 + (Equiv.funUnique (Fin 1) ℤ a).natAbs : ℕ) : ℝ)⁻¹ ^ 2 :=
      funext fun a ↦ by
        rw [sobolevWeight_zero_order, Real.sqrt_one, one_smul, zeroOrderHarmonicCoeff_norm_sq]
    rw [heq]
    exact ((Equiv.funUnique (Fin 1) ℤ).summable_iff.2 summable_inv_one_add_natAbs_sq.1).mul_left _
  ⟨⟨zeroOrderHarmonicCoeff,
    (memℓp_gen_iff (by norm_num)).2 (by simpa [ENNReal.toReal_ofNat] using hmem_sum)⟩,
    (mem_torusSobolevRealSubmodule_iff 1 0 _).2 fun a ↦ by
      simp only [zeroOrderHarmonicCoeff, Pi.neg_apply, Int.natAbs_neg, star_def,
        Complex.conj_ofReal]⟩
/-- **Erratum witness (Example 5.2.1, `m = 0` divergence)**: there exists `f ∈ sobolevBallReal 1 0`
(`H^0(T) = L^2(T)`) whose Fourier series at `0`, `∑_{a ∈ ℤ} c_a`, fails to be summable. -/
theorem exists_sobolevBallReal_zero_not_summable_fourier :
    ∃ f ∈ sobolevBallReal 1 0,
      ¬ Summable (fun a : Fin 1 → ℤ ↦ (f : TorusSobolev 1 0).coeff a) := by
  have hcoeff (a : Fin 1 → ℤ) :
      (zeroOrderHarmonicWitness : TorusSobolev 1 0).coeff a = zeroOrderHarmonicCoeff a := rfl
  refine ⟨zeroOrderHarmonicWitness, ?_, ?_⟩
  · rw [mem_sobolevBallReal_iff]
    have hsq : ‖(zeroOrderHarmonicWitness : TorusSobolev 1 0)‖ ^ 2 ≤ 1 := by
      rw [norm_sq_eq_tsum_weighted, tsum_congr fun a ↦ by
        rw [sobolevWeight_zero_order, one_mul, hcoeff, zeroOrderHarmonicCoeff_norm_sq],
        tsum_mul_left,
        (Equiv.funUnique (Fin 1) ℤ).tsum_eq (fun k : ℤ ↦ ((1 + k.natAbs : ℕ) : ℝ)⁻¹ ^ 2)]
      nlinarith [summable_inv_one_add_natAbs_sq.2]
    change ‖(zeroOrderHarmonicWitness : TorusSobolev 1 0)‖ ≤ 1
    nlinarith [norm_nonneg (zeroOrderHarmonicWitness : TorusSobolev 1 0)]
  · intro hsum
    have hnat : Summable fun n : ℕ ↦ zeroOrderHarmonicCoeff (fun _ : Fin 1 ↦ (n : ℤ)) :=
      (hsum.congr hcoeff).comp_injective fun n₁ n₂ h ↦ by have h0 := congrFun h 0; exact_mod_cast h0
    have hdiv : Summable fun n : ℕ ↦ (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
      refine ((Complex.reCLM.hasSum hnat.hasSum).summable.mul_left (4 : ℝ)).congr fun n ↦ ?_
      simp only [Complex.reCLM_apply, zeroOrderHarmonicCoeff, Complex.ofReal_re, Int.natAbs_natCast]
      rw [show 1 + n = n + 1 by omega]; field_simp
    exact Real.not_summable_one_div_natCast
      ((summable_nat_add_iff 1).1 (hdiv.congr fun n ↦ by push_cast; rfl))
/-- **Erratum witness (Example 5.2.1, `m = 0` unboundedness)**: for any `M : ℝ`, there exists a
trigonometric polynomial (finitely supported Fourier series) `f ∈ sobolevBallReal 1 0` with
`f(0) = (∑' a, c_a).re > M`. -/
theorem unbounded_evalZero_on_sobolevBallReal_zero (M : ℝ) :
    ∃ f ∈ sobolevBallReal 1 0,
      (Function.support fun a : Fin 1 → ℤ ↦ (f : TorusSobolev 1 0).coeff a).Finite ∧
      M < (∑' a : Fin 1 → ℤ, (f : TorusSobolev 1 0).coeff a).re := by
  let N : ℕ := Nat.ceil ((max M 0) ^ 2) + 1
  let c : (Fin 1 → ℤ) → ℂ := fun a ↦
    if a ∈ modeBoxInt 1 N then (((Real.sqrt (2 * N + 1))⁻¹ : ℝ) : ℂ) else 0
  have hpos : (0 : ℝ) < 2 * (N : ℝ) + 1 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * (N : ℝ) + 1) := Real.sqrt_pos.2 hpos
  have hmem_sum : Summable (fun a : Fin 1 → ℤ ↦ ‖Real.sqrt (sobolevWeight 1 0 a) • c a‖ ^ 2) :=
    summable_of_ne_finset_zero (s := modeBoxInt 1 N) fun a ha ↦ by
      simp only [c, ha, ↓reduceIte, smul_zero, norm_zero, zero_pow two_ne_zero]
  let fC : TorusSobolev 1 0 :=
    ⟨c, (memℓp_gen_iff (by norm_num)).2 (by simpa [ENNReal.toReal_ofNat] using hmem_sum)⟩
  let f : TorusSobolevReal 1 0 := ⟨fC, (mem_torusSobolevRealSubmodule_iff 1 0 fC).2 fun a ↦ by
    have hna : -a ∈ modeBoxInt 1 N ↔ a ∈ modeBoxInt 1 N := neg_mem_modeBoxInt_iff
    by_cases ha : a ∈ modeBoxInt 1 N
    · simp only [fC, c, ha, hna.2 ha, ↓reduceIte, star_def, Complex.conj_ofReal]
    · simp only [fC, c, ha, mt hna.1 ha, ↓reduceIte, star_zero]⟩
  have hcard : (modeBoxInt 1 N).card = 2 * N + 1 := by rw [card_modeBoxInt, pow_one]
  refine ⟨f, ?_, (modeBoxInt 1 N).finite_toSet.subset fun a ha ↦ by
      by_contra hnot; rw [Finset.mem_coe] at hnot
      exact ha (by change c a = 0; simp only [c, hnot, ↓reduceIte]), ?_⟩
  · rw [mem_sobolevBallReal_iff]; change ‖fC‖ ≤ 1
    have hsq : ‖fC‖ ^ 2 = 1 := by
      rw [norm_sq_eq_tsum_weighted, tsum_eq_sum (s := modeBoxInt 1 N) fun a ha ↦ by
        simp only [fC, c, ha, ↓reduceIte, norm_zero, zero_pow two_ne_zero, mul_zero]]
      rw [Finset.sum_congr rfl fun a ha ↦ (by
        simp only [sobolevWeight_zero_order, one_mul, fC, c, ha, ↓reduceIte, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.2 hsqrt_pos.le), inv_pow, Real.sq_sqrt hpos.le] :
        sobolevWeight 1 0 a * ‖fC.coeff a‖ ^ 2 = (2 * (N : ℝ) + 1)⁻¹),
        Finset.sum_const, hcard, nsmul_eq_mul]; push_cast; exact mul_inv_cancel₀ hpos.ne'
    nlinarith [norm_nonneg fC]
  · have htsum : (∑' a : Fin 1 → ℤ, (f : TorusSobolev 1 0).coeff a) =
        (((Real.sqrt (2 * (N : ℝ) + 1)) : ℝ) : ℂ) := by
      rw [tsum_eq_sum (s := modeBoxInt 1 N) fun a ha ↦ by
            change c a = 0; simp only [c, ha, ↓reduceIte],
        Finset.sum_congr rfl fun a ha ↦ (by change c a = _; simp only [c, ha, ↓reduceIte] :
          (f : TorusSobolev 1 0).coeff a = (((Real.sqrt (2 * (N : ℝ) + 1))⁻¹ : ℝ) : ℂ)),
        Finset.sum_const, hcard, nsmul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul]
      congr 1; push_cast
      rw [show (2 * (N : ℝ) + 1) * (Real.sqrt (2 * (N : ℝ) + 1))⁻¹ = Real.sqrt (2 * (N : ℝ) + 1) *
        (Real.sqrt (2 * (N : ℝ) + 1) * (Real.sqrt (2 * (N : ℝ) + 1))⁻¹) by
          rw [← mul_assoc, Real.mul_self_sqrt hpos.le], mul_inv_cancel₀ hsqrt_pos.ne', mul_one]
    rw [htsum, Complex.ofReal_re]
    have hMsq : (max M 0) ^ 2 < 2 * (N : ℝ) + 1 := by
      have hceil := Nat.le_ceil ((max M 0) ^ 2)
      have hN : (N : ℝ) = (Nat.ceil ((max M 0) ^ 2) : ℝ) + 1 := by simp [N]
      linarith
    exact (le_max_left M 0).trans_lt ((Real.lt_sqrt (le_max_right M 0)).2 hMsq)

end ZeroOrderErratum

end Papers.arxiv_2401_07734
