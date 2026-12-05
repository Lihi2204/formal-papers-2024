module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Graham L. Giller, "An Analytic Solution for
   Asset Allocation with a Multivariate Laplace Distribution", arXiv:2411.08967 (v1),
   https://arxiv.org/abs/2411.08967. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_08967.Defs

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import TauCeti.MeasureTheory.Integral.Bochner.Affine

/-!
# Elliptically Symmetric Asset Allocation and Multivariate GED Moments

Formalization of Sections 1.1 and 1.2 of Graham L. Giller, *An Analytic Solution for Asset
Allocation with a Multivariate Laplace Distribution* (`arXiv:2411.08967v1`), proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Elliptically symmetric scaling and Gaussian specialization** (`section Section1Ellipsoidal`):
  - `scalingFunction_const_mul`: scale invariance of `\Psi_\nu(x)` under positive/nonzero scalar
    rescalings of the radial generator `f`.
  - `scalingFunction_gaussian`, `isCriticalRoot_gaussian`, `ellipsoidalHolding_gaussian`: for a
    Normal generator `f(u) = \exp(-u / 2)`, `\Psi_\nu(x) = 1` identically (`\eqnlab{psifun}`),
    recovering the classical Markowitz holding (`\eqnlab{ellipsoidal}`, `\eqnlab{xsolve}`).
- **Generalized Error Distribution normalization, moments, and covariance** (`section Section1GED`):
  - `gedCovScale_half`, `gedPDF_half`: specialization to the multivariate Normal law at
    `\kappa = 1/2` (`\eqnlab{multipdf}`, `\eqnlab{vsigma}`).
  - `gedPDF_integral_eq_one`, `gedPDF_mean`, `gedPDF_covariance`, `gedPDF_radial_integral`:
    exact normalization to `1`, mean `\alpha`, covariance matrix
    `V = \mathrm{gedCovScale}(n, \kappa) \cdot S`, and radial expectation formula in all
    dimensions `1 \le n` (`\eqnlab{multipdf}`, `\eqnlab{vsigma}`).

## Source correspondence

- Section 1.1 (`\eqnlab{ellipsoidal}`–`\eqnlab{xsolve}`): `section Section1Ellipsoidal`.
- Section 1.2 (`\eqnlab{multipdf}`, `\eqnlab{vsigma}`): `section Section1GED`.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped MatrixOrder Nat RealInnerProductSpace Topology

attribute [local instance] Matrix.instPreOrder Matrix.instPartialOrder
  Matrix.instNonnegSpectrumClass

namespace Papers.arxiv_2411_08967

section Section1Ellipsoidal

variable {n : ℕ}

/-- Scale invariance of `scalingFunction`: multiplying the radial generator `f` by any nonzero
constant `c` leaves `\Psi_\nu(x)` unchanged (`\eqnlab{psifun}`). -/
theorem scalingFunction_const_mul {c : ℝ} (hc : c ≠ 0) (f : ℝ → ℝ) (ν x : ℝ) :
    scalingFunction (fun u ↦ c * f u) ν x = scalingFunction f ν x := by
  rw [scalingFunction_def, scalingFunction_def]
  have hnum : (∫ g in Ioi (0 : ℝ), (c * f (g ^ 2)) * Real.besselI ν (g * x) * g ^ (ν + 1)) =
      c * ∫ g in Ioi (0 : ℝ), f (g ^ 2) * Real.besselI ν (g * x) * g ^ (ν + 1) := by
    simp_rw [mul_assoc, integral_const_mul]
  have hden : (∫ g in Ioi (0 : ℝ), (c * f (g ^ 2)) * Real.besselI (ν - 1) (g * x) * g ^ ν) =
      c * ∫ g in Ioi (0 : ℝ), f (g ^ 2) * Real.besselI (ν - 1) (g * x) * g ^ ν := by
    simp_rw [mul_assoc, integral_const_mul]
  rw [hnum, hden, mul_div_mul_left _ _ hc]

private lemma integral_exp_neg_sq_div_two_mul_besselI_mul_rpow
    {μ x : ℝ} (hμ : -1 < μ) (hx : 0 < x) :
    ∫ g in Ioi (0 : ℝ), Real.exp (-g ^ 2 / 2) * Real.besselI μ (g * x) * g ^ (μ + 1) =
      x ^ μ * Real.exp (x ^ 2 / 2) := by
  let T : ℕ → ℝ → ℝ := fun j g ↦
    ((x / 2) ^ (2 * j + μ) / (j ! * Real.Gamma (j + μ + 1))) *
      (g ^ (2 * j + 2 * μ + 1) * Real.exp (-(1 / 2 : ℝ) * g ^ 2))
  have hGamma_pos : ∀ j : ℕ, 0 < Real.Gamma ((j : ℝ) + μ + 1) := fun j ↦
    Real.Gamma_pos_of_pos (by linarith [j.cast_nonneg (α := ℝ)])
  have hc_pos : ∀ j : ℕ, 0 < (x / 2) ^ (2 * j + μ) / (j ! * Real.Gamma (j + μ + 1)) := by
    intro j
    have hg := hGamma_pos j
    positivity
  have hT_nonneg : ∀ j : ℕ, ∀ g ∈ Ioi (0 : ℝ), 0 ≤ T j g := by
    intro j g hg
    have hg0 : 0 < g := mem_Ioi.mp hg
    have hc := (hc_pos j).le
    dsimp [T]
    positivity
  have hT_sum : ∀ g ∈ Ioi (0 : ℝ),
      ∑' j : ℕ, T j g = Real.exp (-g ^ 2 / 2) * Real.besselI μ (g * x) * g ^ (μ + 1) := by
    intro g hg
    have hg0 : 0 < g := mem_Ioi.mp hg
    have hsum := ((Real.hasSum_besselI μ (g * x)).mul_left (Real.exp (-g ^ 2 / 2))).mul_right
      (g ^ (μ + 1))
    refine HasSum.tsum_eq ?_
    refine hsum.congr_fun fun j ↦ ?_
    dsimp [T]
    have hmul : (g * x / 2) ^ (2 * (j : ℝ) + μ) =
        g ^ (2 * (j : ℝ) + μ) * (x / 2) ^ (2 * (j : ℝ) + μ) := by
      rw [mul_div_assoc, Real.mul_rpow hg0.le (by positivity)]
    have hpow : g ^ (2 * (j : ℝ) + μ) * g ^ (μ + 1) = g ^ (2 * (j : ℝ) + 2 * μ + 1) := by
      rw [← Real.rpow_add hg0]
      congr 1
      ring
    have hexp : Real.exp (-g ^ 2 / 2) = Real.exp (-(1 / 2 : ℝ) * g ^ 2) := by
      congr 1
      ring
    rw [hmul, hexp, ← hpow]
    ring
  have hT_int : ∀ j : ℕ, Integrable (T j) (volume.restrict (Ioi (0 : ℝ))) := by
    intro j
    have hi : IntegrableOn (fun g : ℝ ↦ g ^ (2 * (j : ℝ) + 2 * μ + 1) *
        Real.exp (-(1 / 2 : ℝ) * g ^ 2)) (Ioi 0) :=
      integrableOn_rpow_mul_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)
        (by linarith [j.cast_nonneg (α := ℝ)])
    simpa [T, mul_neg] using hi.const_mul
      ((x / 2) ^ (2 * (j : ℝ) + μ) / (j ! * Real.Gamma (j + μ + 1)))
  have hT_val : ∀ j : ℕ,
      ∫ g in Ioi (0 : ℝ), T j g = x ^ μ * ((x ^ 2 / 2) ^ j / (j ! : ℝ)) := by
    intro j
    dsimp [T]
    rw [integral_const_mul]
    have hint := integral_rpow_mul_exp_neg_mul_rpow (p := 2)
      (q := 2 * (j : ℝ) + 2 * μ + 1) (b := 1 / 2) (by norm_num)
      (by linarith [j.cast_nonneg (α := ℝ)]) (by norm_num)
    simp_rw [Real.rpow_two] at hint
    rw [hint]
    have hq1 : (-(2 * (j : ℝ) + 2 * μ + 1 + 1) / 2) = -((j : ℝ) + μ + 1) := by ring
    have hq2 : (2 * (j : ℝ) + 2 * μ + 1 + 1) / 2 = (j : ℝ) + μ + 1 := by ring
    rw [hq1, hq2, one_div, Real.inv_rpow (by norm_num), Real.rpow_neg (by norm_num), inv_inv]
    have h2 : (2 : ℝ) ^ ((j : ℝ) + μ + 1) * (2 : ℝ)⁻¹ = (2 : ℝ) ^ ((j : ℝ) + μ) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add (by norm_num)]
      congr 1
      ring
    have hx_split : (x / 2) ^ (2 * (j : ℝ) + μ) =
        x ^ (2 * (j : ℝ) + μ) * (2 : ℝ) ^ (-(2 * (j : ℝ) + μ)) := by
      rw [div_eq_mul_inv, Real.mul_rpow hx.le (by positivity),
        ← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num)]
      congr 2
      ring
    have h2pow : (2 : ℝ) ^ (-(2 * (j : ℝ) + μ)) * (2 : ℝ) ^ ((j : ℝ) + μ) =
        (2 : ℝ) ^ (-(j : ℝ)) := by
      rw [← Real.rpow_add (by norm_num)]
      congr 1
      ring
    have hxp : x ^ (2 * (j : ℝ) + μ) = x ^ μ * (x ^ 2) ^ j := by
      have hexp : 2 * (j : ℝ) + μ = μ + ((2 * j : ℕ) : ℝ) := by push_cast; ring
      rw [hexp, Real.rpow_add hx, Real.rpow_natCast, pow_mul]
    have h2j : (2 : ℝ) ^ (-(j : ℝ)) = ((2 : ℝ) ^ j)⁻¹ := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_natCast]
    have hGamma_ne : Real.Gamma ((j : ℝ) + μ + 1) ≠ 0 := (hGamma_pos j).ne'
    calc
      ((x / 2) ^ (2 * (j : ℝ) + μ) / (↑j ! * Real.Gamma (↑j + μ + 1))) *
          ((2 : ℝ) ^ ((j : ℝ) + μ + 1) * (2 : ℝ)⁻¹ * Real.Gamma (↑j + μ + 1))
          = ((x / 2) ^ (2 * (j : ℝ) + μ) *
              ((2 : ℝ) ^ ((j : ℝ) + μ + 1) * (2 : ℝ)⁻¹)) / (j ! : ℝ) := by
            field_simp [hGamma_ne]
      _ = (x ^ (2 * (j : ℝ) + μ) *
            ((2 : ℝ) ^ (-(2 * (j : ℝ) + μ)) * (2 : ℝ) ^ ((j : ℝ) + μ))) / (j ! : ℝ) := by
          rw [h2, hx_split]
          ring
      _ = x ^ μ * ((x ^ 2 / 2) ^ j / (j ! : ℝ)) := by
          rw [h2pow, hxp, h2j, div_pow]
          ring
  have hnorm_val : ∀ j : ℕ,
      ∫ g in Ioi (0 : ℝ), ‖T j g‖ = x ^ μ * ((x ^ 2 / 2) ^ j / (j ! : ℝ)) := by
    intro j
    rw [← hT_val j]
    refine setIntegral_congr_fun measurableSet_Ioi fun g hg ↦ ?_
    exact Real.norm_of_nonneg (hT_nonneg j g hg)
  have hsum_norm : Summable fun j : ℕ ↦ ∫ g in Ioi (0 : ℝ), ‖T j g‖ := by
    simp_rw [hnorm_val]
    have hexp_sum : HasSum (fun j : ℕ ↦ (x ^ 2 / 2) ^ j / (j ! : ℝ)) (Real.exp (x ^ 2 / 2)) := by
      rw [Real.exp_eq_exp_ℝ]
      exact NormedSpace.expSeries_div_hasSum_exp (x ^ 2 / 2)
    exact (hexp_sum.mul_left (x ^ μ)).summable
  have htsum := integral_tsum_of_summable_integral_norm hT_int hsum_norm
  have hcongr : ∫ g in Ioi (0 : ℝ), (∑' j : ℕ, T j g) =
      ∫ g in Ioi (0 : ℝ), Real.exp (-g ^ 2 / 2) * Real.besselI μ (g * x) * g ^ (μ + 1) :=
    setIntegral_congr_fun measurableSet_Ioi hT_sum
  rw [← hcongr, ← htsum]
  have hexp_sum : HasSum (fun j : ℕ ↦ x ^ μ * ((x ^ 2 / 2) ^ j / (j ! : ℝ)))
      (x ^ μ * Real.exp (x ^ 2 / 2)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp (x ^ 2 / 2)).mul_left (x ^ μ)
  calc
    ∑' j : ℕ, ∫ g in Ioi (0 : ℝ), T j g
        = ∑' j : ℕ, x ^ μ * ((x ^ 2 / 2) ^ j / (j ! : ℝ)) := by simp_rw [hT_val]
    _ = x ^ μ * Real.exp (x ^ 2 / 2) := hexp_sum.tsum_eq

/-- For a Normal return generator `f(u) = exp (-u / 2)`, the scaling function `\Psi_\nu(x)` equals
`1` identically for all `\nu > 0` and `x > 0` (`\eqnlab{psifun}`). -/
theorem scalingFunction_gaussian {ν x : ℝ} (hν : 0 < ν) (hx : 0 < x) :
    scalingFunction (fun u ↦ Real.exp (-u / 2)) ν x = 1 := by
  rw [scalingFunction_def]
  have hnum := integral_exp_neg_sq_div_two_mul_besselI_mul_rpow (by linarith : -1 < ν) hx
  have hden := integral_exp_neg_sq_div_two_mul_besselI_mul_rpow (by linarith : -1 < ν - 1) hx
  have hsub : ν - 1 + 1 = ν := by ring
  rw [hsub] at hden
  rw [hnum, hden]
  have hexp_ne : Real.exp (x ^ 2 / 2) ≠ 0 := (Real.exp_pos _).ne'
  have hpow_ne : x ^ (ν - 1) ≠ 0 := (Real.rpow_pos_of_pos hx _).ne'
  have hx_ne : x ≠ 0 := hx.ne'
  rw [Real.rpow_sub hx, Real.rpow_one]
  field_simp [hexp_ne, hpow_ne, hx_ne]

/-- For a Normal return generator and positive-definite scaling matrix `S`, `x = \sqrt{\alpha^T
S^{-1} \alpha}` satisfies the critical root equation (`\eqnlab{xsolve}`). -/
theorem isCriticalRoot_gaussian {n : ℕ} (hn : 0 < n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {α : EuclideanSpace ℝ (Fin n)} (hα : α ≠ 0) :
    IsCriticalRoot (fun u ↦ Real.exp (-u / 2)) n S α (mahalanobisDist S α 0) := by
  rw [isCriticalRoot_iff]
  have hmah_pos : 0 < mahalanobisDist S α 0 := by
    rw [mahalanobisDist_apply, sub_zero]
    exact Real.sqrt_pos.mpr (ProbabilityTheory.mahalanobisForm_pos_of_ne_zero hS hα)
  have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  refine ⟨hmah_pos, ?_⟩
  rw [scalingFunction_gaussian hn_pos hmah_pos, mul_one]

/-- Under a Normal return generator, the ellipsoidal holding function specializes to the classical
mean-variance portfolio `\lambda^{-1} S^{-1} \alpha` (`\eqnlab{ellipsoidal}`). -/
theorem ellipsoidalHolding_gaussian {n : ℕ} (hn : 0 < n) {S : Matrix (Fin n) (Fin n) ℝ}
    (hS : S.PosDef) {α : EuclideanSpace ℝ (Fin n)} (hα : α ≠ 0) (lam : ℝ) :
    ellipsoidalHolding (fun u ↦ Real.exp (-u / 2)) lam S α (mahalanobisDist S α 0) =
      lam⁻¹ • S⁻¹.toEuclideanLin α := by
  have hmah_pos : 0 < mahalanobisDist S α 0 := by
    rw [mahalanobisDist_apply, sub_zero]
    exact Real.sqrt_pos.mpr (ProbabilityTheory.mahalanobisForm_pos_of_ne_zero hS hα)
  have hn_pos : (0 : ℝ) < (n : ℝ) / 2 := by positivity
  rw [ellipsoidalHolding_def, scalingFunction_gaussian hn_pos hmah_pos, mul_one]

end Section1Ellipsoidal

section Section1GED

variable {n : ℕ}

/-- For `\kappa = 1 / 2`, the GED covariance-to-scale factor `gedCovScale n (1 / 2)` equals `1`
(`\eqnlab{vsigma}`). -/
theorem gedCovScale_half (n : ℕ) : gedCovScale n (1 / 2) = 1 := by
  rw [gedCovScale_def]
  have h1 : (((n : ℝ) + 2) * (1 / 2 : ℝ)) = 1 + (n : ℝ) * (1 / 2) := by ring
  have h2 : (1 + 1 / 2 : ℝ) = 3 * (1 / 2) := by ring
  have hg1 : Real.Gamma (1 + (n : ℝ) * (1 / 2)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hg2 : Real.Gamma (3 * (1 / 2 : ℝ)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  rw [h1, h2]
  field_simp [hg1, hg2]

/-- For `\kappa = 1 / 2`, the multivariate GED density reduces to the multivariate normal density
with covariance matrix `S` (`\eqnlab{multipdf}`). -/
theorem gedPDF_half (S : Matrix (Fin n) (Fin n) ℝ) (α r : EuclideanSpace ℝ (Fin n)) :
    gedPDF S α (1 / 2) r =
      (Real.sqrt ((2 * Real.pi) ^ n * S.det))⁻¹ *
        Real.exp (-mahalanobisDistSq S r α / 2) := by
  rw [gedPDF_def]
  dsimp only
  have hc : Real.Gamma (3 * (1 / 2 : ℝ)) / Real.Gamma (1 / 2) = 1 / 2 := by
    have h32 : (3 * (1 / 2 : ℝ)) = 1 / 2 + 1 := by ring
    rw [h32, Real.Gamma_add_one (by norm_num)]
    have hg : Real.Gamma (1 / 2 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    field_simp [hg]
  have hg_n : Real.Gamma (1 + (n : ℝ) / 2) / Real.Gamma (1 + (n : ℝ) * (1 / 2)) = 1 := by
    have hmul : (n : ℝ) * (1 / 2) = (n : ℝ) / 2 := by ring
    rw [hmul, div_self (Real.Gamma_pos_of_pos (by positivity)).ne']
  have hpow : (1 / 2 : ℝ) ^ ((n : ℝ) / 2) = (Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by
    calc
      (1 / 2 : ℝ) ^ ((n : ℝ) / 2)
          = (2 : ℝ) ^ (-((n : ℝ) / 2)) := by
            rw [one_div, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity)]
      _ = (Real.sqrt ((2 : ℝ) ^ n))⁻¹ := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) n, ← Real.rpow_mul (by positivity),
            ← Real.rpow_neg (by positivity)]
          congr 1
          ring
  have hexp : 1 / (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  have hsqrt :
      (Real.sqrt (Real.pi ^ n * S.det))⁻¹ * (Real.sqrt ((2 : ℝ) ^ n))⁻¹ =
        (Real.sqrt ((2 * Real.pi) ^ n * S.det))⁻¹ := by
    rw [← mul_inv, mul_comm (Real.sqrt (Real.pi ^ n * S.det)),
      ← Real.sqrt_mul (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ n), ← mul_assoc, ← mul_pow]
  rw [hc, hg_n, hpow, hexp, Real.rpow_one, mul_one, mul_assoc, mul_comm (1 / 2 : ℝ),
    ← mul_assoc (Real.sqrt (Real.pi ^ n * S.det))⁻¹, hsqrt]
  ring_nf

private def whiteningEquiv {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := (CFC.sqrt S).toEuclideanLin
      invFun := ((CFC.sqrt S)⁻¹).toEuclideanLin
      map_add' := map_add _
      map_smul' := map_smul _
      left_inv := fun x ↦ by
        have hu : IsUnit (CFC.sqrt S).det := by
          rw [isUnit_iff_ne_zero]
          have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
          intro h0
          have hp := hS.det_pos
          rw [← hsq, Matrix.det_mul, h0, mul_zero] at hp
          exact lt_irrefl 0 hp
        ext i
        simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hu,
          Matrix.one_mulVec]
      right_inv := fun x ↦ by
        have hu : IsUnit (CFC.sqrt S).det := by
          rw [isUnit_iff_ne_zero]
          have hsq : CFC.sqrt S * CFC.sqrt S = S := CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg
          intro h0
          have hp := hS.det_pos
          rw [← hsq, Matrix.det_mul, h0, mul_zero] at hp
          exact lt_irrefl 0 hp
        ext i
        simp only [Matrix.toLpLin_apply, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu,
          Matrix.one_mulVec] }

private lemma det_whiteningEquiv {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef) :
    |LinearMap.det (whiteningEquiv hS : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| =
      Real.sqrt S.det := by
  have hlin : (whiteningEquiv hS : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n)) =
      (CFC.sqrt S).toEuclideanLin := rfl
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have hconj : (CFC.sqrt S).toEuclideanLin = e.conj (Matrix.toLin' (CFC.sqrt S)) := by
    ext x i
    simp [e, Matrix.toEuclideanLin, Matrix.toLpLin_apply, LinearEquiv.conj_apply]
  have hsqrt_det : (CFC.sqrt S).det = Real.sqrt S.det := by
    have hnonneg : 0 ≤ (CFC.sqrt S).det :=
      (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).det_nonneg
    have hmul : (CFC.sqrt S).det * (CFC.sqrt S).det = S.det := by
      rw [← Matrix.det_mul, CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
    exact ((Real.sqrt_eq_iff_mul_self_eq hS.posSemidef.det_nonneg hnonneg).mpr hmul.symm).symm
  rw [hlin, hconj, LinearEquiv.conj_apply, LinearMap.comp_assoc, LinearMap.det_conj,
    LinearMap.det_toLin', hsqrt_det]
  exact abs_of_nonneg (Real.sqrt_nonneg _)

private lemma mahalanobisDistSq_whiteningEquiv {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (α z : EuclideanSpace ℝ (Fin n)) :
    mahalanobisDistSq S (α + whiteningEquiv hS z) α = ‖z‖ ^ 2 := by
  rw [mahalanobisDistSq_def, add_sub_cancel_left, mahalanobisForm_eq_norm_sq_inv_cfcSqrt hS]
  change ‖(whiteningEquiv hS).symm ((whiteningEquiv hS) z)‖ ^ 2 = ‖z‖ ^ 2
  rw [(whiteningEquiv hS).symm_apply_apply]

private lemma integrableOn_rpow_mul_exp_neg_mul_rpow_Ioi {p q b : ℝ} (hp : 0 < p) (hq : -1 < q)
    (hb : 0 < b) :
    IntegrableOn (fun g : ℝ ↦ g ^ q * Real.exp (-b * g ^ p)) (Ioi 0) := by
  have hgam : IntegrableOn (fun u : ℝ ↦ Real.exp (-u) * u ^ ((q + 1) / p - 1)) (Ioi 0) :=
    Real.GammaIntegral_convergent (div_pos (by linarith) hp)
  have hmeas : Measurable (fun g : ℝ ↦ g ^ q * Real.exp (-b * g ^ p)) :=
    (measurable_id.pow_const q).mul ((measurable_const.mul (measurable_id.pow_const p)).exp)
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have hae : 0 ≤ᵐ[volume.restrict (Ioi 0)] fun g : ℝ ↦ g ^ q * Real.exp (-b * g ^ p) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with g hg
    have hg0 : 0 ≤ g := le_of_lt hg
    positivity
  rw [hasFiniteIntegral_iff_ofReal hae]
  have hint_pos : 0 < ∫ g in Ioi (0 : ℝ), g ^ q * Real.exp (-b * g ^ p) := by
    rw [integral_rpow_mul_exp_neg_mul_rpow hp hq hb]
    have h1 : 0 < b ^ (-(q + 1) / p) := Real.rpow_pos_of_pos hb _
    have h2 : 0 < 1 / p := one_div_pos.mpr hp
    have h3 : 0 < Real.Gamma ((q + 1) / p) := Real.Gamma_pos_of_pos (div_pos (by linarith) hp)
    positivity
  have hboch : (∫⁻ g in Ioi (0 : ℝ), ENNReal.ofReal (g ^ q * Real.exp (-b * g ^ p))).toReal =
      ∫ g in Ioi (0 : ℝ), g ^ q * Real.exp (-b * g ^ p) := by
    rw [← integral_eq_lintegral_of_nonneg_ae hae hmeas.aestronglyMeasurable]
  by_contra htop
  rw [not_lt, top_le_iff] at htop
  rw [htop, ENNReal.toReal_top] at hboch
  linarith

private def gedStandardNormProfile (n : ℕ) (κ g : ℝ) : ℝ :=
  let c := Real.Gamma (3 * κ) / Real.Gamma κ
  (Real.sqrt (Real.pi ^ n))⁻¹ *
    (Real.Gamma (1 + (n : ℝ) / 2) / Real.Gamma (1 + (n : ℝ) * κ)) *
    c ^ ((n : ℝ) / 2) *
    Real.exp (-((c * g ^ 2) ^ (1 / (2 * κ))))

private lemma gedStandardNormProfile_nonneg (n : ℕ) {κ : ℝ} (hκ : 0 < κ) (g : ℝ) :
    0 ≤ gedStandardNormProfile n κ g := by
  unfold gedStandardNormProfile
  dsimp only
  positivity

private lemma gedPDF_whitened {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (α z : EuclideanSpace ℝ (Fin n)) (κ : ℝ) :
    Real.sqrt S.det * gedPDF S α κ (α + whiteningEquiv hS z) =
      gedStandardNormProfile n κ ‖z‖ := by
  rw [gedPDF_def, gedStandardNormProfile, mahalanobisDistSq_whiteningEquiv hS]
  dsimp only
  have hsqrt : Real.sqrt (Real.pi ^ n * S.det) = Real.sqrt (Real.pi ^ n) * Real.sqrt S.det :=
    Real.sqrt_mul (by positivity) S.det
  have hdet_ne : Real.sqrt S.det ≠ 0 := (Real.sqrt_pos.mpr hS.det_pos).ne'
  rw [hsqrt, mul_inv]
  ring_nf
  rw [mul_right_comm (Real.sqrt S.det), mul_inv_cancel₀ hdet_ne, one_mul]

private lemma integrable_rpow_norm_mul_gedStandardNormProfile (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 < κ)
    (m : ℕ) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ‖z‖ ^ m * gedStandardNormProfile n κ ‖z‖) := by
  have : NeZero n := ⟨by omega⟩
  rw [MeasureTheory.integrable_fun_norm_addHaar (μ := volume)
    (f := fun g : ℝ ↦ g ^ m * gedStandardNormProfile n κ g)]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul, gedStandardNormProfile]
  set c := Real.Gamma (3 * κ) / Real.Gamma κ
  have hc : 0 < c := div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos hκ)
  have h1 : IntegrableOn
      (fun g : ℝ ↦ g ^ ((n : ℝ) - 1 + (m : ℝ)) * Real.exp (-(c ^ (1 / (2 * κ))) * g ^ (1 / κ)))
      (Ioi 0) := by
    refine integrableOn_rpow_mul_exp_neg_mul_rpow_Ioi (one_div_pos.mpr hκ) ?_
      (Real.rpow_pos_of_pos hc _)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Nat.cast_nonneg (α := ℝ) m]
  set K := (Real.sqrt (Real.pi ^ n))⁻¹ *
    (Real.Gamma (1 + (n : ℝ) / 2) / Real.Gamma (1 + (n : ℝ) * κ)) * c ^ ((n : ℝ) / 2)
  have h1K : IntegrableOn
      (fun g : ℝ ↦ K *
        (g ^ ((n : ℝ) - 1 + (m : ℝ)) * Real.exp (-(c ^ (1 / (2 * κ))) * g ^ (1 / κ))))
      (Ioi 0) := h1.const_mul K
  refine h1K.congr_fun (fun g hg ↦ ?_) measurableSet_Ioi
  have hg0 : 0 < g := mem_Ioi.mp hg
  have hn_cast : (g ^ (n - 1) : ℝ) = g ^ ((n : ℝ) - 1) := by
    rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]
  have hm_cast : (g ^ m : ℝ) = g ^ (m : ℝ) := (Real.rpow_natCast g m).symm
  have hpow_g : g ^ (n - 1) * g ^ m = g ^ ((n : ℝ) - 1 + (m : ℝ)) := by
    rw [hn_cast, hm_cast, ← Real.rpow_add hg0]
  have hexp_g : (c * g ^ 2) ^ (1 / (2 * κ)) = c ^ (1 / (2 * κ)) * g ^ (1 / κ) := by
    rw [Real.mul_rpow hc.le (sq_nonneg g), ← Real.rpow_natCast g 2, ← Real.rpow_mul hg0.le]
    congr 2
    push_cast
    field_simp [hκ.ne']
  rw [hexp_g]
  calc
    K * (g ^ ((n : ℝ) - 1 + (m : ℝ)) * Real.exp (-(c ^ (1 / (2 * κ))) * g ^ (1 / κ)))
        = K * ((g ^ (n - 1) * g ^ m) * Real.exp (-(c ^ (1 / (2 * κ))) * g ^ (1 / κ))) := by
          rw [hpow_g]
    _ = g ^ (n - 1) * (g ^ m * (K * Real.exp (-((c ^ (1 / (2 * κ))) * g ^ (1 / κ))))) := by
          rw [neg_mul]; ring

private lemma integral_rpow_norm_mul_gedStandardNormProfile (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 < κ)
    (m : ℕ) :
    ∫ z : EuclideanSpace ℝ (Fin n), ‖z‖ ^ m * gedStandardNormProfile n κ ‖z‖ =
      (Real.Gamma (3 * κ) / Real.Gamma κ) ^ (-((m : ℝ) / 2)) *
        (Real.Gamma (((n : ℝ) + (m : ℝ)) * κ) / Real.Gamma ((n : ℝ) * κ)) := by
  have : NeZero n := ⟨by omega⟩
  rw [MeasureTheory.integral_fun_norm_addHaar (μ := volume)
    (f := fun g : ℝ ↦ g ^ m * gedStandardNormProfile n κ g)]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul, gedStandardNormProfile,
    EuclideanSpace.volume_ball, Fintype.card_fin, Measure.real, ENNReal.ofReal_one, one_pow,
    one_mul]
  have hvol_nonneg : 0 ≤ Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) :=
    div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
      (Real.Gamma_pos_of_pos (add_pos_of_nonneg_of_pos (by positivity) zero_lt_one)).le
  rw [ENNReal.toReal_ofReal hvol_nonneg, nsmul_eq_mul, ← mul_assoc]
  set c := Real.Gamma (3 * κ) / Real.Gamma κ
  have hc : 0 < c := div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos hκ)
  set K := (Real.sqrt (Real.pi ^ n))⁻¹ *
    (Real.Gamma (1 + (n : ℝ) / 2) / Real.Gamma (1 + (n : ℝ) * κ)) * c ^ ((n : ℝ) / 2)
  have hcongr :
      (∫ g in Ioi (0 : ℝ),
          g ^ (n - 1) * (g ^ m * (K * Real.exp (-((c * g ^ 2) ^ (1 / (2 * κ))))))) =
        K * ∫ g in Ioi (0 : ℝ),
          g ^ ((n : ℝ) - 1 + (m : ℝ)) * Real.exp (-(c ^ (1 / (2 * κ))) * g ^ (1 / κ)) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun g hg ↦ ?_
    have hg0 : 0 < g := mem_Ioi.mp hg
    have hn_cast : (g ^ (n - 1) : ℝ) = g ^ ((n : ℝ) - 1) := by
      rw [← Real.rpow_natCast, Nat.cast_sub hn, Nat.cast_one]
    have hm_cast : (g ^ m : ℝ) = g ^ (m : ℝ) := (Real.rpow_natCast g m).symm
    have hpow_g : g ^ (n - 1) * g ^ m = g ^ ((n : ℝ) - 1 + (m : ℝ)) := by
      rw [hn_cast, hm_cast, ← Real.rpow_add hg0]
    have hexp_g : (c * g ^ 2) ^ (1 / (2 * κ)) = c ^ (1 / (2 * κ)) * g ^ (1 / κ) := by
      rw [Real.mul_rpow hc.le (sq_nonneg g), ← Real.rpow_natCast g 2, ← Real.rpow_mul hg0.le]
      congr 2
      push_cast
      field_simp [hκ.ne']
    rw [hexp_g, ← hpow_g, neg_mul]
    ring
  have hq_gt : -1 < (n : ℝ) - 1 + (m : ℝ) := by
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [Nat.cast_nonneg (α := ℝ) m]
  rw [hcongr, integral_rpow_mul_exp_neg_mul_rpow (one_div_pos.mpr hκ) hq_gt
    (Real.rpow_pos_of_pos hc _)]
  have hexp_simpl : ((n : ℝ) - 1 + (m : ℝ) + 1) / (1 / κ) = ((n : ℝ) + (m : ℝ)) * κ := by
    field_simp [hκ.ne']
    ring
  have hexp_neg : -((n : ℝ) - 1 + (m : ℝ) + 1) / (1 / κ) = -(((n : ℝ) + (m : ℝ)) * κ) := by
    field_simp [hκ.ne']
    ring
  rw [hexp_simpl, hexp_neg, ← Real.rpow_mul hc.le]
  have hpow_c : c ^ (1 / (2 * κ) * -(((n : ℝ) + (m : ℝ)) * κ)) =
      c ^ (-((n : ℝ) / 2) + -((m : ℝ) / 2)) := by
    congr 1
    field_simp [hκ.ne']
    ring
  rw [hpow_c, Real.rpow_add hc]
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hgam_half : Real.Gamma ((n : ℝ) / 2 + 1) = ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) :=
    Real.Gamma_add_one (by positivity)
  have hgam_half1 : Real.Gamma (1 + (n : ℝ) / 2) = ((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2) := by
    rw [add_comm]
    exact hgam_half
  have hgam_nk : Real.Gamma (1 + (n : ℝ) * κ) = ((n : ℝ) * κ) * Real.Gamma ((n : ℝ) * κ) := by
    rw [add_comm]
    exact Real.Gamma_add_one (by positivity)
  have hsqrt_pow : ∀ (k : ℕ) {a : ℝ}, 0 ≤ a → Real.sqrt (a ^ k) = Real.sqrt a ^ k := by
    intro k a ha
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, Real.sqrt_mul (pow_nonneg ha k), ih, pow_succ]
  have hpi_eq : Real.sqrt (Real.pi ^ n) = Real.sqrt Real.pi ^ n := hsqrt_pow n Real.pi_nonneg
  have hpi_ne : Real.sqrt Real.pi ^ n ≠ 0 := by positivity
  have hgh_ne : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hgnk_ne : Real.Gamma ((n : ℝ) * κ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hcn_ne : c ^ ((n : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hc _).ne'
  have hcn_inv : c ^ ((n : ℝ) / 2) * c ^ (-((n : ℝ) / 2)) = 1 := by
    rw [← Real.rpow_add hc, add_neg_cancel, Real.rpow_zero]
  dsimp only [K]
  rw [hpi_eq, hgam_half, hgam_half1, hgam_nk, one_div_one_div]
  calc
    (n : ℝ) * (Real.sqrt Real.pi ^ n / ((n : ℝ) / 2 * Real.Gamma ((n : ℝ) / 2))) *
        ((Real.sqrt Real.pi ^ n)⁻¹ * (((n : ℝ) / 2 * Real.Gamma ((n : ℝ) / 2)) /
          ((n : ℝ) * κ * Real.Gamma ((n : ℝ) * κ))) * c ^ ((n : ℝ) / 2) *
          (c ^ (-((n : ℝ) / 2)) * c ^ (-((m : ℝ) / 2)) * κ *
            Real.Gamma (((n : ℝ) + (m : ℝ)) * κ)))
      = (c ^ ((n : ℝ) / 2) * c ^ (-((n : ℝ) / 2))) *
          (c ^ (-((m : ℝ) / 2)) *
            (Real.Gamma (((n : ℝ) + (m : ℝ)) * κ) / Real.Gamma ((n : ℝ) * κ))) := by
        field_simp [hn_pos.ne', hκ.ne', hpi_ne, hgh_ne, hgnk_ne]
    _ = c ^ (-((m : ℝ) / 2)) *
          (Real.Gamma (((n : ℝ) + (m : ℝ)) * κ) / Real.Gamma ((n : ℝ) * κ)) := by
        rw [hcn_inv, one_mul]

/-- The multivariate Generalized Error Distribution density integrates to `1` over `\mathbb{R}^n`
for every dimension `1 \le n`, shape parameter `0 < \kappa`, positive definite scaling matrix `S`,
and location vector `\alpha` (`\eqnlab{multipdf}`). -/
theorem gedPDF_integral_eq_one (hn : 1 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (α : EuclideanSpace ℝ (Fin n)) {κ : ℝ} (hκ : 0 < κ) :
    ∫ r : EuclideanSpace ℝ (Fin n), gedPDF S α κ r = 1 := by
  let L := whiteningEquiv hS
  have hsurj : ((fun z : EuclideanSpace ℝ (Fin n) ↦ α + L z) '' univ) = univ := by
    ext r
    simp only [mem_image, mem_univ, true_and, iff_true]
    exact ⟨L.symm (r - α), by simp⟩
  have haff := ContinuousLinearEquiv.integral_image_affine L α (fun r ↦ gedPDF S α κ r) univ volume
  rw [hsurj, setIntegral_univ, setIntegral_univ] at haff
  rw [haff]
  dsimp only [L]
  simp_rw [det_whiteningEquiv hS, smul_eq_mul, gedPDF_whitened hS]
  have h0 := integral_rpow_norm_mul_gedStandardNormProfile hn hκ 0
  norm_num at h0
  rw [div_self (Real.Gamma_pos_of_pos (by positivity)).ne'] at h0
  exact h0

/-- The mean of the multivariate Generalized Error Distribution with location `\alpha`, positive
definite scaling matrix `S`, and `0 < \kappa` equals `\alpha` (`\eqnlab{multipdf}`). -/
theorem gedPDF_mean (hn : 1 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (α : EuclideanSpace ℝ (Fin n)) {κ : ℝ} (hκ : 0 < κ) :
    ∫ r : EuclideanSpace ℝ (Fin n), gedPDF S α κ r • r = α := by
  let L := whiteningEquiv hS
  have hsurj : ((fun z : EuclideanSpace ℝ (Fin n) ↦ α + L z) '' univ) = univ := by
    ext r
    simp only [mem_image, mem_univ, true_and, iff_true]
    exact ⟨L.symm (r - α), by simp⟩
  have haff := ContinuousLinearEquiv.integral_image_affine L α
    (fun r ↦ gedPDF S α κ r • r) univ volume
  rw [hsurj, setIntegral_univ, setIntegral_univ] at haff
  rw [haff]
  have hint_z :
      Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ gedStandardNormProfile n κ ‖z‖ • z) := by
    have hnorm := integrable_rpow_norm_mul_gedStandardNormProfile hn hκ 1
    simp only [pow_one] at hnorm
    have hmeas :
        Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦ gedStandardNormProfile n κ ‖z‖ • z) := by
      unfold gedStandardNormProfile
      fun_prop
    refine hnorm.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
    rw [norm_smul, Real.norm_of_nonneg (gedStandardNormProfile_nonneg n hκ ‖z‖), mul_comm]
  have hodd : ∫ z : EuclideanSpace ℝ (Fin n), gedStandardNormProfile n κ ‖z‖ • z = 0 := by
    let Tneg := LinearIsometryEquiv.neg ℝ (E := EuclideanSpace ℝ (Fin n))
    let TnegM := Tneg.toHomeomorph.toMeasurableEquiv
    have hmp : MeasurePreserving TnegM volume volume := Tneg.measurePreserving
    have hneg := hmp.integral_comp'
      (fun z : EuclideanSpace ℝ (Fin n) ↦ gedStandardNormProfile n κ ‖z‖ • z)
    have hneg_eval : ∀ z : EuclideanSpace ℝ (Fin n),
        gedStandardNormProfile n κ ‖TnegM z‖ • TnegM z =
          -(gedStandardNormProfile n κ ‖z‖ • z) := by
      intro z
      have htz : TnegM z = -z := rfl
      rw [htz, norm_neg, smul_neg]
    simp_rw [hneg_eval, integral_neg] at hneg
    have h2 :
        (2 : ℝ) • (∫ z : EuclideanSpace ℝ (Fin n), gedStandardNormProfile n κ ‖z‖ • z) = 0 := by
      rw [two_smul]
      exact add_eq_zero_iff_eq_neg.mpr hneg.symm
    exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
  have hlin_zero : ∫ z : EuclideanSpace ℝ (Fin n), gedStandardNormProfile n κ ‖z‖ • L z = 0 := by
    have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ gedStandardNormProfile n κ ‖z‖ • L z) =
        fun z ↦ L (gedStandardNormProfile n κ ‖z‖ • z) :=
      funext fun z ↦ (L.map_smul _ _).symm
    rw [heq, L.integral_comp_comm, hodd, map_zero]
  have hint0 : Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ gedStandardNormProfile n κ ‖z‖) := by
    simpa using integrable_rpow_norm_mul_gedStandardNormProfile hn hκ 0
  have hint_lin :
      Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ gedStandardNormProfile n κ ‖z‖ • L z) := by
    have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ gedStandardNormProfile n κ ‖z‖ • L z) =
        fun z ↦ L (gedStandardNormProfile n κ ‖z‖ • z) :=
      funext fun z ↦ (L.map_smul _ _).symm
    rw [heq]
    exact L.toContinuousLinearMap.integrable_comp hint_z
  have hsplit :
      (∫ z : EuclideanSpace ℝ (Fin n),
          |LinearMap.det (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| •
            (gedPDF S α κ (α + L z) • (α + L z))) =
        (∫ z : EuclideanSpace ℝ (Fin n), gedStandardNormProfile n κ ‖z‖ • α) +
          ∫ z : EuclideanSpace ℝ (Fin n), gedStandardNormProfile n κ ‖z‖ • L z := by
    rw [← integral_add (hint0.smul_const α) hint_lin]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [det_whiteningEquiv hS, smul_add, smul_add, smul_smul, smul_smul, gedPDF_whitened hS]
  rw [hsplit, hlin_zero, add_zero, integral_smul_const]
  have h0 : ∫ z : EuclideanSpace ℝ (Fin n), gedStandardNormProfile n κ ‖z‖ = 1 := by
    have h0' := integral_rpow_norm_mul_gedStandardNormProfile hn hκ 0
    norm_num at h0'
    rw [div_self (Real.Gamma_pos_of_pos (by positivity)).ne'] at h0'
    exact h0'
  rw [h0, one_smul]

private def coordFlipEquiv (k : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun z := WithLp.toLp 2 (fun m ↦ if m = k then -z m else z m)
  invFun z := WithLp.toLp 2 (fun m ↦ if m = k then -z m else z m)
  map_add' x y := by
    ext m
    simp only [WithLp.ofLp_add, Pi.add_apply]
    split_ifs <;> ring
  map_smul' c x := by
    ext m
    simp only [WithLp.ofLp_smul, Pi.smul_apply, RingHom.id_apply, smul_eq_mul]
    split_ifs <;> ring
  left_inv z := by
    ext m
    dsimp only
    split_ifs <;> ring
  right_inv z := by
    ext m
    dsimp only
    split_ifs <;> ring
  norm_map' z := by
    simp only [PiLp.norm_eq_of_L2, Real.norm_eq_abs, sq_abs]
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp]
    split_ifs <;> ring

private def coordSwapEquiv (k l : Fin n) :
    EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun z := WithLp.toLp 2 (fun m ↦ z (Equiv.swap k l m))
  invFun z := WithLp.toLp 2 (fun m ↦ z (Equiv.swap k l m))
  map_add' x y := by ext m; rfl
  map_smul' c x := by ext m; rfl
  left_inv z := by ext m; simp
  right_inv z := by ext m; simp
  norm_map' z := by
    simp only [PiLp.norm_eq_of_L2, Real.norm_eq_abs, sq_abs]
    congr 1
    exact Equiv.sum_comp (Equiv.swap k l) (fun m ↦ z m ^ 2)

private lemma integrable_coord_mul_gedStandardNormProfile (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 < κ)
    (k l : Fin n) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦
      z k * z l * gedStandardNormProfile n κ ‖z‖) := by
  have hnorm := integrable_rpow_norm_mul_gedStandardNormProfile hn hκ 2
  have hmeas : Measurable (fun z : EuclideanSpace ℝ (Fin n) ↦
      z k * z l * gedStandardNormProfile n κ ‖z‖) := by
    unfold gedStandardNormProfile
    fun_prop
  refine hnorm.mono' hmeas.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_nonneg (gedStandardNormProfile_nonneg n hκ ‖z‖)]
  have hk : |z k| ≤ ‖z‖ := PiLp.norm_apply_le z k
  have hl : |z l| ≤ ‖z‖ := PiLp.norm_apply_le z l
  have hprod : |z k| * |z l| ≤ ‖z‖ ^ 2 := by
    nlinarith [norm_nonneg z, abs_nonneg (z k), abs_nonneg (z l)]
  exact mul_le_mul_of_nonneg_right hprod (gedStandardNormProfile_nonneg n hκ ‖z‖)

private lemma integrable_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    Integrable (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ s, f i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have heq : (fun z : EuclideanSpace ℝ (Fin n) ↦ ∑ i ∈ insert a s, f i z) =
        fun z ↦ f a z + ∑ i ∈ s, f i z :=
      funext fun z ↦ Finset.sum_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {ι : Type*} (s : Finset ι)
    {f : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i)) :
    (∫ z : EuclideanSpace ℝ (Fin n), ∑ i ∈ s, f i z) =
      ∑ i ∈ s, ∫ z : EuclideanSpace ℝ (Fin n), f i z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_real s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_coord_mul_gedStandardNormProfile_offDiag (κ : ℝ)
    {k l : Fin n} (hkl : k ≠ l) :
    ∫ z : EuclideanSpace ℝ (Fin n), z k * z l * gedStandardNormProfile n κ ‖z‖ = 0 := by
  let T := coordFlipEquiv k
  let TM := T.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving TM volume volume := T.measurePreserving
  have hcomp := hmp.integral_comp'
    (fun z : EuclideanSpace ℝ (Fin n) ↦ z k * z l * gedStandardNormProfile n κ ‖z‖)
  have hval : ∀ z : EuclideanSpace ℝ (Fin n),
      (TM z) k * (TM z) l * gedStandardNormProfile n κ ‖TM z‖ =
        -(z k * z l * gedStandardNormProfile n κ ‖z‖) := by
    intro z
    have hnorm : ‖TM z‖ = ‖z‖ := T.norm_map z
    rw [hnorm]
    simp only [TM, Homeomorph.toMeasurableEquiv_coe, LinearIsometryEquiv.coe_toHomeomorph,
      T, coordFlipEquiv, LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk,
      LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp, ↓reduceIte, hkl.symm]
    ring
  simp_rw [hval, integral_neg] at hcomp
  linarith

private lemma integral_coord_sq_gedStandardNormProfile (hn : 1 ≤ n) {κ : ℝ} (hκ : 0 < κ)
    (k : Fin n) :
    ∫ z : EuclideanSpace ℝ (Fin n), z k * z k * gedStandardNormProfile n κ ‖z‖ =
      gedCovScale n κ := by
  have hswap : ∀ l : Fin n,
      ∫ z : EuclideanSpace ℝ (Fin n), z l * z l * gedStandardNormProfile n κ ‖z‖ =
        ∫ z : EuclideanSpace ℝ (Fin n), z k * z k * gedStandardNormProfile n κ ‖z‖ := by
    intro l
    let T := coordSwapEquiv k l
    let TM := T.toHomeomorph.toMeasurableEquiv
    have hmp : MeasurePreserving TM volume volume := T.measurePreserving
    have hcomp := hmp.integral_comp'
      (fun z : EuclideanSpace ℝ (Fin n) ↦ z k * z k * gedStandardNormProfile n κ ‖z‖)
    have hval : ∀ z : EuclideanSpace ℝ (Fin n),
        (TM z) k * (TM z) k * gedStandardNormProfile n κ ‖TM z‖ =
          z l * z l * gedStandardNormProfile n κ ‖z‖ := by
      intro z
      have hnorm : ‖TM z‖ = ‖z‖ := T.norm_map z
      rw [hnorm]
      simp [TM, T, coordSwapEquiv]
    simp_rw [hval] at hcomp
    exact hcomp
  have hsum :
      (∑ l : Fin n, ∫ z : EuclideanSpace ℝ (Fin n), z l * z l * gedStandardNormProfile n κ ‖z‖) =
        ∫ z : EuclideanSpace ℝ (Fin n), ‖z‖ ^ 2 * gedStandardNormProfile n κ ‖z‖ := by
    rw [← integral_finset_sum_real Finset.univ fun l _ ↦
      integrable_coord_mul_gedStandardNormProfile hn hκ l l]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [← Finset.sum_mul, PiLp.norm_sq_eq_of_L2]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    simp [Real.norm_eq_abs, sq]
  simp_rw [hswap, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  rw [integral_rpow_norm_mul_gedStandardNormProfile hn hκ 2] at hsum
  have hn_ne : (n : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcov :
      ((Real.Gamma (3 * κ) / Real.Gamma κ) ^ (-((2 : ℕ) : ℝ) / 2) *
          (Real.Gamma (((n : ℝ) + ((2 : ℕ) : ℝ)) * κ) / Real.Gamma ((n : ℝ) * κ))) / (n : ℝ) =
        gedCovScale n κ := by
    rw [gedCovScale_def]
    push_cast
    have hgam1 : Real.Gamma (1 + κ) = κ * Real.Gamma κ := by
      rw [add_comm]
      exact Real.Gamma_add_one hκ.ne'
    have hgam_nk : Real.Gamma (1 + (n : ℝ) * κ) = ((n : ℝ) * κ) * Real.Gamma ((n : ℝ) * κ) := by
      rw [add_comm]
      exact Real.Gamma_add_one (by positivity)
    set c := Real.Gamma (3 * κ) / Real.Gamma κ
    have hc : 0 < c := div_pos (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos hκ)
    have hpow : c ^ (-(2 : ℝ) / 2) = c⁻¹ := by
      rw [show -(2 : ℝ) / 2 = -1 by norm_num, Real.rpow_neg_one]
    have hgk_ne : Real.Gamma κ ≠ 0 := (Real.Gamma_pos_of_pos hκ).ne'
    have hg3_ne : Real.Gamma (3 * κ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hgnk_ne : Real.Gamma ((n : ℝ) * κ) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    rw [hpow, hgam1, hgam_nk]
    dsimp [c]
    field_simp [hn_ne, hκ.ne', hgk_ne, hg3_ne, hgnk_ne]
  exact (eq_div_of_mul_eq hn_ne (by linarith)).trans hcov

/-- Entrywise covariance matrix formula for the multivariate Generalized Error Distribution:
`\int (r_i - \alpha_i)(r_j - \alpha_j) f(r \mid \alpha, S, \kappa)\,dr =
(\mathrm{gedCovScale}(n, \kappa) \cdot S)_{i,j}` for every `1 \le n`, `0 < \kappa`, and
`S.PosDef` (`\eqnlab{vsigma}`). -/
theorem gedPDF_covariance (hn : 1 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (α : EuclideanSpace ℝ (Fin n)) {κ : ℝ} (hκ : 0 < κ) (i j : Fin n) :
    ∫ r : EuclideanSpace ℝ (Fin n), (r i - α i) * (r j - α j) * gedPDF S α κ r =
      (gedCovScale n κ • S) i j := by
  let L := whiteningEquiv hS
  let A := CFC.sqrt S
  have hsurj : ((fun z : EuclideanSpace ℝ (Fin n) ↦ α + L z) '' univ) = univ := by
    ext r
    simp only [mem_image, mem_univ, true_and, iff_true]
    exact ⟨L.symm (r - α), by simp⟩
  have haff := ContinuousLinearEquiv.integral_image_affine L α
    (fun r ↦ (r i - α i) * (r j - α j) * gedPDF S α κ r) univ volume
  rw [hsurj, setIntegral_univ, setIntegral_univ] at haff
  rw [haff]
  have hdecomp : ∀ z : EuclideanSpace ℝ (Fin n),
      |LinearMap.det (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| •
          (((α + L z) i - α i) * ((α + L z) j - α j) * gedPDF S α κ (α + L z)) =
        ∑ k : Fin n, ∑ l : Fin n,
          (A i k * A j l) * (z k * z l * gedStandardNormProfile n κ ‖z‖) := by
    intro z
    simp only [WithLp.ofLp_add, Pi.add_apply, add_sub_cancel_left]
    rw [det_whiteningEquiv hS, smul_eq_mul,
      ← mul_assoc ((Real.sqrt S.det)), mul_comm (Real.sqrt S.det), mul_assoc,
      gedPDF_whitened hS]
    have hLi : (L z) i = ∑ k : Fin n, A i k * z k := by
      simp [L, whiteningEquiv, A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    have hLj : (L z) j = ∑ l : Fin n, A j l * z l := by
      simp [L, whiteningEquiv, A, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    rw [hLi, hLj, Finset.sum_mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  simp_rw [hdecomp]
  rw [integral_finset_sum_real Finset.univ fun k _ ↦
    integrable_finset_sum_real Finset.univ fun l _ ↦
      (integrable_coord_mul_gedStandardNormProfile hn hκ k l).const_mul (A i k * A j l)]
  have hinner : ∀ k : Fin n,
      (∫ z : EuclideanSpace ℝ (Fin n), ∑ l : Fin n,
          (A i k * A j l) * (z k * z l * gedStandardNormProfile n κ ‖z‖)) =
        A i k * A j k * gedCovScale n κ := by
    intro k
    rw [integral_finset_sum_real Finset.univ fun l _ ↦
      (integrable_coord_mul_gedStandardNormProfile hn hκ k l).const_mul (A i k * A j l)]
    rw [Finset.sum_eq_single k]
    · rw [integral_const_mul, integral_coord_sq_gedStandardNormProfile hn hκ k]
    · intro l _ hlk
      rw [integral_const_mul,
        integral_coord_mul_gedStandardNormProfile_offDiag κ hlk.symm, mul_zero]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  simp_rw [hinner]
  have hAsymm : A.IsSymm := by
    rw [Matrix.IsSymm, ← Matrix.conjTranspose_eq_transpose_of_trivial]
    exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian.eq
  have hAsq : (A * A) i j = S i j := by
    rw [CFC.sqrt_mul_sqrt_self S hS.posSemidef.nonneg]
  simp only [Matrix.smul_apply, smul_eq_mul, ← hAsq, Matrix.mul_apply]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hjk : A k j = A j k := congrFun (congrFun hAsymm j) k
  rw [hjk]
  ring

/-- General-dimension radial expectation formula for the multivariate Generalized Error
Distribution: for `1 \le n`, `S.PosDef`, `\alpha`, and `\kappa`, expectations of radial
observables `\psi(g)` (`g = \sqrt{(r - \alpha)^T S^{-1} (r - \alpha)}`) reduce to 1D integrals
on `(0, \infty)`. -/
theorem gedPDF_radial_integral (hn : 1 ≤ n) {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosDef)
    (α : EuclideanSpace ℝ (Fin n)) (κ : ℝ) (ψ : ℝ → ℝ) :
    ∫ r : EuclideanSpace ℝ (Fin n), ψ (mahalanobisDist S r α) * gedPDF S α κ r =
      let c := Real.Gamma (3 * κ) / Real.Gamma κ
      ∫ g in Ioi (0 : ℝ),
        ψ g * ((n : ℝ) * (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)) *
          g ^ (n - 1) *
          ((Real.sqrt (Real.pi ^ n))⁻¹ *
            (Real.Gamma (1 + (n : ℝ) / 2) / Real.Gamma (1 + (n : ℝ) * κ)) *
            c ^ ((n : ℝ) / 2) *
            Real.exp (-((c * g ^ 2) ^ (1 / (2 * κ)))))) := by
  let L := whiteningEquiv hS
  have hsurj : ((fun z : EuclideanSpace ℝ (Fin n) ↦ α + L z) '' univ) = univ := by
    ext r
    simp only [mem_image, mem_univ, true_and, iff_true]
    exact ⟨L.symm (r - α), by simp⟩
  have haff := ContinuousLinearEquiv.integral_image_affine L α
    (fun r ↦ ψ (mahalanobisDist S r α) * gedPDF S α κ r) univ volume
  rw [hsurj, setIntegral_univ, setIntegral_univ] at haff
  rw [haff]
  have hwhiten : ∀ z : EuclideanSpace ℝ (Fin n),
      |LinearMap.det (L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n))| •
          (ψ (mahalanobisDist S (α + L z) α) * gedPDF S α κ (α + L z)) =
        ψ ‖z‖ * gedStandardNormProfile n κ ‖z‖ := by
    intro z
    rw [det_whiteningEquiv hS, smul_eq_mul, mahalanobisDist_def,
      mahalanobisDistSq_whiteningEquiv hS, Real.sqrt_sq (norm_nonneg z), ← mul_assoc,
      mul_comm (Real.sqrt S.det), mul_assoc, gedPDF_whitened hS]
  simp_rw [hwhiten]
  have : NeZero n := ⟨by omega⟩
  rw [MeasureTheory.integral_fun_norm_addHaar (μ := volume)
    (f := fun g : ℝ ↦ ψ g * gedStandardNormProfile n κ g)]
  simp only [finrank_euclideanSpace_fin, smul_eq_mul, gedStandardNormProfile,
    EuclideanSpace.volume_ball, Fintype.card_fin, Measure.real, ENNReal.ofReal_one, one_pow,
    one_mul]
  have hvol_nonneg : 0 ≤ Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1) :=
    div_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
      (Real.Gamma_pos_of_pos (add_pos_of_nonneg_of_pos (by positivity) zero_lt_one)).le
  rw [ENNReal.toReal_ofReal hvol_nonneg, nsmul_eq_mul, ← mul_assoc,
    ← integral_const_mul ((n : ℝ) * (Real.sqrt Real.pi ^ n / Real.Gamma ((n : ℝ) / 2 + 1)))]
  refine setIntegral_congr_fun measurableSet_Ioi fun g _ ↦ ?_
  ring

end Section1GED

end Papers.arxiv_2411_08967

end
