module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. S. Abril-Bermúdez, C. J. Quimbay, J. E.
   Trinidad-Segovia, M. A Sánchez-Granero, "Path Integral for Multiplicative Noise: Generalized
   Fokker-Planck Equation and Entropy Production Rate in Stochastic Processes With Threshold",
   arXiv:2410.01387 (v1), https://arxiv.org/abs/2410.01387. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Cumulant
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.TaylorExpansion
public import Papers.arxiv_2410_01387.Defs
public import TauCeti.Analysis.Bochner.CharFun.Inversion
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential
public import TauCeti.MeasureTheory.Group.Convolution.Power

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Cumulant Generating Functions and Stochastic Path Integrals for `arXiv:2410.01387v1`

Formalizes Sections 2, 3.1, 3.2 and Appendices A–B of `arXiv:2410.01387v1` under standard Lean
axioms: `charFun_zero_eq_one`, `charFun_density_zero_eq_one`, `cgf_real_zero_eq_zero`,
`moment_eq_neg_I_pow_mul_iteratedDeriv_charFun`, `cumulant_eq_iteratedDeriv_cgf`,
`iteratedDeriv_mgf_zero_eq_moment_of_mem`, `coeff_polyCGF_eq_cumulant`,
`charFun_gaussianReal_eq_cexp_bmCGF`, `literalPlusSignDensity`,
`fourier_inversion_plus_sign_counterexample`, `fourier_inversion_repaired`,
`coeff_two_det_one_add_X_smul`, `coeff_two_det_one_add_X_smul_real`,
`det_one_add_smul_taylor_two`, `det_one_add_smul_isBigO`, `det_exp_smul_eq_exp_trace`,
`det_exp_smul_taylor_two_isBigO`, `det_one_add_smul_add_sq_isBigO`,
`det_one_add_smul_sub_det_exp_isBigO`, `discreteNoiseMap`, `discreteNoiseJacobian`,
`isLowerTriangular_discreteNoiseJacobian`, `det_fderiv_discreteNoiseMap`,
`tendsto_normalized_det_discreteNoiseMap`, `sts_jacobian_time_deriv_discrepancy`,
`exp_sts_jacobian_endpoint_factor`, `hasDerivAt_gidpLagrangian_xdot`,
`gidpHamiltonian_eq_legendre`, `msrjdHamiltonian_eq_gidpHamiltonian_whiteNoise`,
`integral_exp_gidpLagrangian_whiteNoise`, `omLagrangian_sign_discrepancy`,
`discrete_telescoping_phase`, `discrete_telescoping_phase_boundary_counterexample`,
`charFun_iterate_conv`, `driftFreePropagator`, `eq_withDensity_iterate_conv`,
`driftFreePropagator_eq_scaled_density`, and `iterate_conv_eq_scaled_measure`
(`apssamp.tex`).
-/

public section

noncomputable section

namespace Papers.arxiv_2410_01387

open Complex Filter MeasureTheory ProbabilityTheory Real
open scoped BigOperators Matrix Polynomial Topology NNReal

/-! ### Section 2: Cumulant Generating Functions and Fourier Inversion -/

/-- Normalization of a probability measure gives $\widetilde{D}_\eta(0) = 1$ (`Eq. CGF 6`). -/
theorem charFun_zero_eq_one (μ : Measure ℝ) [IsProbabilityMeasure μ] : charFun μ 0 = 1 := by simp

/-- Normalization $\int e^{i \cdot 0 \cdot z} D(z)\,dz = 1$ (`Eq. CGF 6`). -/
theorem charFun_density_zero_eq_one {D : ℝ → ℝ} (hD : ∫ z : ℝ, D z = 1) :
    ∫ z : ℝ, Complex.exp (0 * (z : ℂ) * Complex.I) * (D z : ℂ) = 1 := by
  rw [show (fun z : ℝ ↦ Complex.exp (0 * (z : ℂ) * Complex.I) * (D z : ℂ)) = fun z ↦ (D z : ℂ)
      from funext fun z ↦ by simp, integral_complex_ofReal, hD, Complex.ofReal_one]

/-- Real cumulant generating function vanishes at $0$ (`Eq. CGF 6`). -/
theorem cgf_real_zero_eq_zero {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] : ProbabilityTheory.cgf X μ 0 = 0 := by simp

/-- Raw moments from iterated derivatives of `charFun` at $0$ (`Eq. CGF 4`). -/
theorem moment_eq_neg_I_pow_mul_iteratedDeriv_charFun {μ : Measure ℝ} [IsFiniteMeasure μ]
    {n : ℕ} (hint : MemLp id n μ) : (-Complex.I) ^ n * iteratedDeriv n (charFun μ) 0 =
      ((ProbabilityTheory.moment id n μ : ℝ) : ℂ) := by
  rw [MeasureTheory.iteratedDeriv_charFun_zero hint, ← mul_assoc, ← mul_pow,
    show (-Complex.I * Complex.I : ℂ) = 1 by simp, one_pow, one_mul, ProbabilityTheory.moment_def]
  simp

/-- The $n$-th cumulant equals the $n$-th iterated derivative of `cgf` at $0$ (`Eq. CGF 5`). -/
theorem cumulant_eq_iteratedDeriv_cgf {Ω : Type*} [MeasurableSpace Ω] (X : Ω → ℝ) (n : ℕ)
    (μ : Measure Ω) : ProbabilityTheory.cumulant X n μ =
      iteratedDeriv n (ProbabilityTheory.cgf X μ) 0 := ProbabilityTheory.cumulant_def X n μ

/-- The $n$-th derivative of `mgf` at $0$ equals the $n$-th raw moment (`Eq. CGF 4`). -/
theorem iteratedDeriv_mgf_zero_eq_moment_of_mem {Ω : Type*} [MeasurableSpace Ω]
    {X : Ω → ℝ} {μ : Measure Ω} (hX : 0 ∈ interior (ProbabilityTheory.integrableExpSet X μ))
    (n : ℕ) : iteratedDeriv n (ProbabilityTheory.mgf X μ) 0 = ProbabilityTheory.moment X n μ :=
  ProbabilityTheory.iteratedDeriv_mgf_zero_eq_moment hX n

private lemma iteratedDeriv_const_mul_ofReal_pow (a : ℂ) (k n : ℕ) :
    iteratedDeriv n (fun p : ℝ ↦ a * (p : ℂ) ^ k) 0 =
      if k = n then a * (n.factorial : ℂ) else 0 := by
  induction n generalizing a k with
  | zero => cases k <;> simp
  | succ n ih =>
    rw [iteratedDeriv_succ']
    cases k with
    | zero => simp
    | succ m =>
      have hderiv : deriv (fun p : ℝ ↦ a * (p : ℂ) ^ (m + 1)) =
          fun p : ℝ ↦ (a * ((m + 1 : ℕ) : ℂ)) * (p : ℂ) ^ m := funext fun p ↦ by
        have hp : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (m + 1))
            (((m + 1 : ℕ) : ℂ) * (p : ℂ) ^ m) p := by
          simpa using (hasDerivAt_pow (m + 1) (p : ℂ)).comp_ofReal
        simpa [mul_assoc] using (hp.const_mul a).deriv
      rw [hderiv, ih (a * ((m + 1 : ℕ) : ℂ)) m]
      by_cases hm : m = n
      · subst hm; simp [Nat.factorial_succ, mul_left_comm, mul_comm]
      · simp [hm]

private lemma iteratedDeriv_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℂ)
    (hf : ∀ i ∈ s, ContDiff ℝ ⊤ (f i)) (n : ℕ) (x : ℝ) :
    iteratedDeriv n (fun t ↦ ∑ i ∈ s, f i t) x = ∑ i ∈ s, iteratedDeriv n (f i) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv n (fun y ↦ ∑ i ∈ s, f i y) =
      ∑ i ∈ s, iteratedDeriv n (f i) from funext fun t ↦ by simp [ih t],
      deriv_sum fun i hi ↦ (hf i hi).differentiable_iteratedDeriv n (by simp) x]
    simp_rw [← iteratedDeriv_succ]

/-- Extracting $(-i)^n \frac{d^n}{dp^n}\big|_{p=0}$ from `polyCGF c M` recovers $c_n$
(`Eq. CGF 5`). -/
theorem coeff_polyCGF_eq_cumulant (c : ℕ → ℝ) (M n : ℕ) (hn1 : 1 ≤ n) (hnM : n ≤ M) :
    (-Complex.I) ^ n * iteratedDeriv n (polyCGF c M) 0 = (c n : ℂ) := by
  let f : ℕ → ℝ → ℂ := fun k p ↦ ((c k : ℂ) * Complex.I ^ k / (k.factorial : ℂ)) * (p : ℂ) ^ k
  rw [show polyCGF c M = fun p ↦ ∑ k ∈ Finset.Icc 1 M, f k p from funext fun p ↦ by
      rw [polyCGF_def]; exact Finset.sum_congr rfl fun k _ ↦ by simp only [f]; rw [mul_pow]; ring,
    iteratedDeriv_finset_sum (Finset.Icc 1 M) f fun k _ ↦
      contDiff_const.mul (Complex.ofRealCLM.contDiff.pow k)]
  simp_rw [f, iteratedDeriv_const_mul_ofReal_pow _ _ n]
  rw [Finset.sum_ite_eq']; simp only [Finset.mem_Icc.mpr ⟨hn1, hnM⟩, ↓reduceIte]
  rw [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), mul_left_comm,
    ← mul_pow, show (-Complex.I * Complex.I : ℂ) = 1 by simp, one_pow, mul_one]

/-- Characteristic function of `gaussianReal ν (ρ²).toNNReal` is `exp (bmCGF ν ρ q)`. -/
theorem charFun_gaussianReal_eq_cexp_bmCGF (ν ρ q : ℝ) :
    charFun (ProbabilityTheory.gaussianReal ν (ρ ^ 2).toNNReal) q =
      Complex.exp (bmCGF ν ρ q) := by
  rw [ProbabilityTheory.charFun_gaussianReal, bmCGF_def, Real.coe_toNNReal _ (sq_nonneg ρ)]
  congr 1; rw [Complex.ofReal_pow, mul_pow, Complex.I_sq]; ring

/-- Literal `+ipz` Fourier inversion integral in `Eq. CGF 3` (`apssamp.tex:205`). -/
def literalPlusSignDensity (μ : Measure ℝ) (z : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ * (∫ p : ℝ, Complex.exp (Complex.I * (p : ℂ) * (z : ℂ)) * charFun μ p).re

theorem literalPlusSignDensity_def (μ : Measure ℝ) (z : ℝ) :
    literalPlusSignDensity μ z = (2 * Real.pi)⁻¹ *
      (∫ p : ℝ, Complex.exp (Complex.I * (p : ℂ) * (z : ℂ)) * charFun μ p).re := by
  rw [literalPlusSignDensity]

@[simp, grind =] theorem literalPlusSignDensity_apply (μ : Measure ℝ) (z : ℝ) :
    literalPlusSignDensity μ z = (2 * Real.pi)⁻¹ *
      (∫ p : ℝ, Complex.exp (Complex.I * (p : ℂ) * (z : ℂ)) * charFun μ p).re := by
  rw [literalPlusSignDensity]

private lemma complex_gaussian_fourier_integral (d v : ℝ) (hv : 0 < v) :
    (2 * (Real.pi : ℂ))⁻¹ *
        ∫ p : ℝ, Complex.exp (Complex.I * (p : ℂ) * (d : ℂ) - (v : ℂ) * (p : ℂ) ^ 2 / 2) =
      (((Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(d ^ 2 / (2 * v))) : ℝ) : ℂ) := by
  rw [show (fun p : ℝ ↦
      Complex.exp (Complex.I * (p : ℂ) * (d : ℂ) - (v : ℂ) * (p : ℂ) ^ 2 / 2)) =
      fun p : ℝ ↦ Complex.exp ((-((v : ℂ) / 2)) * (p : ℂ) ^ 2 +
        (Complex.I * (d : ℂ)) * (p : ℂ) + 0) from funext fun p ↦ by congr 1; ring,
    integral_cexp_quadratic (by simp only [neg_re, div_ofNat_re, ofReal_re]; linarith)]
  have hpi : ((Real.pi : ℂ) / -(-((v : ℂ) / 2))) ^ (1 / 2 : ℂ) =
      ((Real.sqrt (2 * Real.pi / v) : ℝ) : ℂ) := by
    rw [show (Real.pi : ℂ) / -(-((v : ℂ) / 2)) = ((2 * Real.pi / v : ℝ) : ℂ) by
      push_cast; field_simp [hv.ne'], Real.sqrt_eq_rpow, Complex.ofReal_cpow (by positivity)]
    push_cast; rfl
  have hexp : Complex.exp (0 - (Complex.I * (d : ℂ)) ^ 2 / (4 * -((v : ℂ) / 2))) =
      ((Real.exp (-(d ^ 2 / (2 * v))) : ℝ) : ℂ) := by
    rw [show (0 - (Complex.I * (d : ℂ)) ^ 2 / (4 * -((v : ℂ) / 2))) =
        ((-(d ^ 2 / (2 * v)) : ℝ) : ℂ) from by
      rw [mul_pow, Complex.I_sq]; push_cast; field_simp [hv.ne']; ring, ← Complex.ofReal_exp]
  have hsqrt : (2 * Real.pi)⁻¹ * Real.sqrt (2 * Real.pi / v) = (Real.sqrt (2 * Real.pi * v))⁻¹ :=
    (sq_eq_sq₀ (by positivity) (by positivity)).mp (by
      rw [mul_pow, inv_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      field_simp [hv.ne'])
  rw [hpi, hexp, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_assoc, hsqrt]

private lemma complex_gaussian_fourier_integral_re (d v : ℝ) (hv : 0 < v) :
    (2 * Real.pi)⁻¹ * (∫ p : ℝ,
        Complex.exp (Complex.I * (p : ℂ) * (d : ℂ) - (v : ℂ) * (p : ℂ) ^ 2 / 2)).re =
      (Real.sqrt (2 * Real.pi * v))⁻¹ * Real.exp (-(d ^ 2 / (2 * v))) := by
  have h := congrArg Complex.re (complex_gaussian_fourier_integral d v hv)
  rwa [show (2 * (Real.pi : ℂ))⁻¹ = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
    Complex.re_ofReal_mul, Complex.ofReal_re] at h

/-- **Note 1**: `literalPlusSignDensity (gaussianReal 1 1) = gaussianPDFReal (-1) 1`. -/
theorem fourier_inversion_plus_sign_eq_reflected_gaussian (z : ℝ) :
    literalPlusSignDensity (ProbabilityTheory.gaussianReal 1 1) z =
      ProbabilityTheory.gaussianPDFReal (-1) 1 z := by
  rw [literalPlusSignDensity_def, ProbabilityTheory.gaussianPDFReal_def,
    show (fun p : ℝ ↦ Complex.exp (Complex.I * (p : ℂ) * (z : ℂ)) *
        charFun (ProbabilityTheory.gaussianReal 1 1) p) =
      fun p : ℝ ↦ Complex.exp (Complex.I * (p : ℂ) * ((z + 1 : ℝ) : ℂ) -
        ((1 : ℝ) : ℂ) * (p : ℂ) ^ 2 / 2) from funext fun p ↦ by
      rw [ProbabilityTheory.charFun_gaussianReal, ← Complex.exp_add]; congr 1
      simp only [NNReal.coe_one, Complex.ofReal_one, Complex.ofReal_add]; ring]
  simpa [NNReal.coe_one, show (z + 1) ^ 2 = (z - -1) ^ 2 by ring, neg_div] using
    complex_gaussian_fourier_integral_re (z + 1) 1 one_pos

/-- **Note 1 (disproof of `Eq. CGF 3`)**: At `z = 1`, `+ipz` fails on `gaussianReal 1 1`. -/
theorem fourier_inversion_plus_sign_counterexample :
    literalPlusSignDensity (ProbabilityTheory.gaussianReal 1 1) 1 ≠
      ProbabilityTheory.gaussianPDFReal 1 1 1 := by
  rw [fourier_inversion_plus_sign_eq_reflected_gaussian, ProbabilityTheory.gaussianPDFReal_def]
  exact ne_of_lt (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by norm_num)) (by positivity))

/-- **Note 1 (measure-level disproof)**: `literalPlusSignDensity` flips the mean to `-1`. -/
theorem fourier_inversion_plus_sign_measure_ne :
    ProbabilityTheory.gaussianReal 1 1 ≠ volume.withDensity (fun z ↦
      ENNReal.ofReal (literalPlusSignDensity (ProbabilityTheory.gaussianReal 1 1) z)) := by
  rw [show (fun z ↦
        ENNReal.ofReal (literalPlusSignDensity (ProbabilityTheory.gaussianReal 1 1) z))
      = ProbabilityTheory.gaussianPDF (-1) 1 from funext fun z ↦ by
        rw [fourier_inversion_plus_sign_eq_reflected_gaussian, ProbabilityTheory.gaussianPDF],
    ← ProbabilityTheory.gaussianReal_of_var_ne_zero _ one_ne_zero,
    ne_eq, ProbabilityTheory.gaussianReal_ext_iff]; norm_num

/-- **Note 1 (repaired `Eq. CGF 3`)**: `-ipz` in `charFunDensity` recovers `μ`. -/
theorem fourier_inversion_repaired {μ : Measure ℝ} [IsFiniteMeasure μ]
    (h : Integrable (charFun μ)) :
    μ = volume.withDensity (fun z ↦ ENNReal.ofReal (MeasureTheory.Measure.charFunDensity μ z)) :=
  MeasureTheory.Measure.eq_withDensity_charFunDensity h

/-- For `gaussianReal m v` (`v ≠ 0`), `charFunDensity` coincides with `gaussianPDFReal m v`. -/
theorem fourier_inversion_repaired_gaussianReal {m : ℝ} {v : ℝ≥0} (hv : v ≠ 0) (z : ℝ) :
    MeasureTheory.Measure.charFunDensity (ProbabilityTheory.gaussianReal m v) z =
      ProbabilityTheory.gaussianPDFReal m v z := by
  rw [MeasureTheory.Measure.charFunDensity_def, ProbabilityTheory.gaussianPDFReal_def,
    show (fun t : ℝ ↦ Complex.exp (-(t * z * Complex.I)) *
        charFun (ProbabilityTheory.gaussianReal m v) t) =
      fun t : ℝ ↦ Complex.exp (Complex.I * (t : ℂ) * ((m - z : ℝ) : ℂ) -
        ((v : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2) from funext fun t ↦ by
      rw [ProbabilityTheory.charFun_gaussianReal, ← Complex.exp_add]; congr 1; push_cast; ring]
  simpa [show (m - z) ^ 2 = (z - m) ^ 2 by ring, neg_div] using
    complex_gaussian_fourier_integral_re (m - z) v (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv))

/-! ### Section 3: Matrix Determinant Expansion & Stochastic Jacobian (Appendix A) -/

/-- Degree-2 coefficient of $\det(I + X B)$ over any `CommRing R` (`Eq. STS Jacobian 1`, `4`). -/
theorem coeff_two_det_one_add_X_smul {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (B : Matrix n n R) :
    2 * (Matrix.det (1 + (Polynomial.X : Polynomial R) • B.map Polynomial.C)).coeff 2 =
      B.trace ^ 2 - (B ^ 2).trace := by
  classical
  rw [Matrix.coeff_det_one_add_X_smul_eq_sum_minors]
  let g : n × n → R := fun p ↦ B p.1 p.1 * B p.2 p.2 - B p.1 p.2 * B p.2 p.1
  let f : n × n → Finset n := fun p ↦ {p.1, p.2}
  have hpair : ∀ s ∈ Finset.univ.powersetCard 2,
      ∑ p ∈ Finset.univ.offDiag with f p = s, g p =
        2 * (B.submatrix (Subtype.val : s → n) (Subtype.val : s → n)).det := by
    intro s hs
    obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (Finset.mem_powersetCard.mp hs).2
    have hfib : Finset.univ.offDiag.filter (fun p : n × n ↦ f p = {a, b}) = {(a, b), (b, a)} := by
      ext ⟨x, y⟩; simp only [Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton, Prod.ext_iff, f]
      refine ⟨fun ⟨hxy, hset⟩ ↦ ?_, fun h ↦ ?_⟩
      · have hx : x = a ∨ x = b := Finset.mem_insert.mp (by rw [← hset]; simp) |>
          Or.imp id Finset.mem_singleton.mp
        have hy : y = a ∨ y = b := Finset.mem_insert.mp (by rw [← hset]; simp) |>
          Or.imp id Finset.mem_singleton.mp
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
      · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hab, hab.symm, Finset.pair_comm]
    let e : Fin 2 ≃ ({a, b} : Finset n) :=
      ⟨fun i ↦ if i = 0 then ⟨a, Finset.mem_insert_self a _⟩
          else ⟨b, Finset.mem_insert_of_mem (Finset.mem_singleton_self b)⟩,
       fun x ↦ if x.1 = a then 0 else 1, fun i ↦ by fin_cases i <;> simp [hab.symm],
       fun x ↦ Subtype.ext (by rcases Finset.mem_insert.mp x.2 with hx | hx <;>
         [simp [hx]; simp [Finset.mem_singleton.mp hx, hab.symm]])⟩
    rw [hfib, Finset.sum_pair (by simp [hab]), ← Matrix.det_reindex_self e.symm]
    change _ = 2 * (Matrix.of fun i j : Fin 2 ↦ B (e i).1 (e j).1).det
    rw [Matrix.det_fin_two]; simp [e, g]; ring
  rw [← show ∑ p ∈ Finset.univ.offDiag, g p =
      2 * ∑ s ∈ Finset.univ.powersetCard 2,
        (B.submatrix (Subtype.val : s → n) (Subtype.val : s → n)).det from by
    rw [Finset.mul_sum, ← Finset.sum_fiberwise_of_maps_to (fun p hp ↦ Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _, Finset.card_pair (Finset.mem_offDiag.mp hp).2.2⟩) g]
    exact Finset.sum_congr rfl hpair,
    show Finset.univ.offDiag = (Finset.univ ×ˢ Finset.univ).filter fun p : n × n ↦ p.1 ≠ p.2
      from by ext ⟨i, j⟩; simp,
    Finset.sum_filter, Finset.sum_product' (f := fun i j ↦ if i ≠ j then g (i, j) else 0),
    show (∑ i : n, ∑ j : n, if i ≠ j then g (i, j) else 0) = ∑ i : n, ∑ j : n, g (i, j) from
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        by_cases hij : i = j <;> simp [hij, g]]
  simp only [g, Finset.sum_sub_distrib, Matrix.trace, Matrix.diag_apply, pow_two,
    Matrix.mul_apply, Finset.sum_mul_sum]

/-- Over `ℝ`, $[X^2]\det(I + X B) = (\mathrm{Tr}(B)^2 - \mathrm{Tr}(B^2))/2$. -/
theorem coeff_two_det_one_add_X_smul_real {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) :
    (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • B.map Polynomial.C)).coeff 2 =
      (B.trace ^ 2 - (B ^ 2).trace) / 2 := by linarith [coeff_two_det_one_add_X_smul B]

private lemma poly_split_three {R : Type*} [CommRing R] (P : R[X]) :
    P = Polynomial.C (P.coeff 0) + Polynomial.C (P.coeff 1) * Polynomial.X +
      Polynomial.C (P.coeff 2) * Polynomial.X ^ 2 + P.divX.divX.divX * Polynomial.X ^ 3 := by
  have h0 := Polynomial.divX_mul_X_add P; have h1 := Polynomial.divX_mul_X_add P.divX
  have h2 := Polynomial.divX_mul_X_add P.divX.divX
  simp only [Polynomial.coeff_divX] at h1 h2; norm_num at h1 h2
  conv_lhs => rw [← h0, ← h1, ← h2]
  ring

private lemma isBigO_mul_pow_three_of_continuous {g : ℝ → ℝ} (hg : Continuous g) :
    (fun ε : ℝ ↦ ε ^ 3 * g ε) =O[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 3) := by
  have hgO : g =O[𝓝 (0 : ℝ)] (fun _ ↦ (1 : ℝ)) := Asymptotics.isBigO_iff.mpr ⟨‖g 0‖ + 1, by
    filter_upwards [hg.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one ‖g 0‖))]
      with ε hε; simpa using hε.le⟩
  simpa using (Asymptotics.isBigO_refl (fun ε : ℝ ↦ ε ^ 3) (𝓝 0)).mul hgO

/-- Exact polynomial remainder formula for $\det(I + \varepsilon B)$ through order $\varepsilon^2$
(`Eq. STS Jacobian 1`, `4`). -/
theorem det_one_add_smul_taylor_two {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) (ε : ℝ) : (1 + ε • B).det =
      1 + ε * B.trace + (ε ^ 2 / 2) * (B.trace ^ 2 - (B ^ 2).trace) +
        ε ^ 3 * (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) •
          B.map Polynomial.C)).divX.divX.divX.eval ε := by
  set P : Polynomial ℝ := Matrix.det (1 + (Polynomial.X : Polynomial ℝ) • B.map Polynomial.C)
  have hmap (r : ℝ) : (Polynomial.evalRingHom r).mapMatrix
      (1 + (Polynomial.X : Polynomial ℝ) • B.map Polynomial.C) = 1 + r • B := by
    ext i j; by_cases hij : i = j <;> simp [hij] <;> ring
  have heval : P.eval ε = (1 + ε • B).det := by
    rw [← Polynomial.coe_evalRingHom, RingHom.map_det, hmap]
  have hc0 : P.coeff 0 = 1 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, ← Polynomial.coe_evalRingHom, RingHom.map_det, hmap,
      zero_smul, add_zero, Matrix.det_one]
  have hc1 : P.coeff 1 = B.trace := Matrix.coeff_det_one_add_X_smul_one B
  have hc2 : P.coeff 2 = (B.trace ^ 2 - (B ^ 2).trace) / 2 := coeff_two_det_one_add_X_smul_real B
  have hpoly := congrArg (Polynomial.eval ε) (poly_split_three P)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
    Polynomial.eval_pow, heval, hc0, hc1, hc2] at hpoly
  linarith

/-- Second-order asymptotics of $\det(I + \varepsilon B)$ (`Eq. STS Jacobian 1`). -/
theorem det_one_add_smul_isBigO {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℝ) :
    (fun ε : ℝ ↦
      (1 + ε • B).det - (1 + ε * B.trace + (ε ^ 2 / 2) * (B.trace ^ 2 - (B ^ 2).trace))) =O[𝓝 0]
      (fun ε ↦ ε ^ 3) := by
  rw [show (fun ε : ℝ ↦
      (1 + ε • B).det - (1 + ε * B.trace + (ε ^ 2 / 2) * (B.trace ^ 2 - (B ^ 2).trace))) =
      fun ε ↦ ε ^ 3 * (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) •
        B.map Polynomial.C)).divX.divX.divX.eval ε from
    funext fun ε ↦ by linarith [det_one_add_smul_taylor_two B ε]]
  exact isBigO_mul_pow_three_of_continuous (Polynomial.continuous _)

/-- Exact identity $\det(\exp(\varepsilon B)) = \exp(\varepsilon \mathrm{Tr}(B))$
(`Eq. STS Jacobian 2`). -/
theorem det_exp_smul_eq_exp_trace {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℝ)
    (ε : ℝ) : Matrix.det (NormedSpace.exp (ε • B)) = Real.exp (ε * B.trace) := by
  rw [Matrix.det_exp, Matrix.trace_smul, smul_eq_mul, Real.exp_eq_exp_ℝ]

/-- Second-order asymptotics of $\det(\exp(\varepsilon B))$ at $\varepsilon = 0$
(`Eq. STS Jacobian 2`). -/
theorem det_exp_smul_taylor_two_isBigO {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) : (fun ε : ℝ ↦ Matrix.det (NormedSpace.exp (ε • B)) -
      (1 + ε * B.trace + (ε ^ 2 / 2) * B.trace ^ 2)) =O[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 3) := by
  simp_rw [det_exp_smul_eq_exp_trace]
  refine Asymptotics.isBigO_iff.mpr ⟨|B.trace| ^ 3 * ((4 : ℝ) / 6), ?_⟩
  filter_upwards [(by fun_prop : ContinuousAt (fun ε : ℝ ↦ |ε * B.trace|) 0).eventually
    (gt_mem_nhds (by simp : (fun ε : ℝ ↦ |ε * B.trace|) 0 < 1))] with ε hε
  have hbd := Real.exp_bound (x := ε * B.trace) (n := 3) hε.le (by omega)
  have hsum : ∑ m ∈ Finset.range 3, (ε * B.trace) ^ m / (m.factorial : ℝ) =
      1 + ε * B.trace + (ε ^ 2 / 2) * B.trace ^ 2 := by
    simp only [Finset.sum_range_succ, Finset.range_one, Finset.sum_singleton]; norm_num; ring
  rw [hsum] at hbd; rw [Real.norm_eq_abs, Real.norm_eq_abs]
  calc |Real.exp (ε * B.trace) - (1 + ε * B.trace + ε ^ 2 / 2 * B.trace ^ 2)|
      ≤ |ε * B.trace| ^ 3 * (((3 : ℕ).succ : ℝ) / ((3 : ℕ).factorial * (3 : ℕ))) := hbd
    _ ≤ |ε * B.trace| ^ 3 * (4 / 6) :=
        mul_le_mul_of_nonneg_left (by simp [Nat.factorial]; norm_num) (by positivity)
    _ = |B.trace| ^ 3 * (4 / 6) * |ε ^ 3| := by rw [abs_mul, mul_pow, abs_pow]; ring

private lemma det_updateRow_one {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]
    (i : n) (v : n → R) : (Matrix.updateRow (1 : Matrix n n R) i v).det = v i := by
  rw [Matrix.det_apply', Finset.sum_eq_single (1 : Equiv.Perm n)]
  · rw [Finset.prod_eq_single i (fun k _ hki ↦ by simp [Matrix.updateRow_ne hki])
      (fun hi ↦ (hi (Finset.mem_univ i)).elim)]; simp
  · intro σ _ hσ
    obtain ⟨j, hσj⟩ : ∃ j, σ j ≠ j := by by_contra! hall; exact hσ (Equiv.ext hall)
    have hz : ∃ r, Matrix.updateRow (1 : Matrix n n R) i v (σ r) r = 0 := by
      by_cases hji : σ j = i
      · have hσi : σ i ≠ i := fun hi ↦ by
          have hjeq := σ.injective (hji.trans hi.symm); rw [← hjeq] at hi; exact hσj hi
        exact ⟨i, by rw [Matrix.updateRow_ne hσi]; exact Matrix.one_apply_ne hσi⟩
      · exact ⟨j, by rw [Matrix.updateRow_ne hji]; exact Matrix.one_apply_ne hσj⟩
    rcases hz with ⟨r, hr⟩
    exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ r) hr)
  · intro hmem; exact (hmem (Finset.mem_univ 1)).elim

/-- Second-order expansion $\det(I + \varepsilon B + \frac{\varepsilon^2}{2} B^2) =
\det(I + \varepsilon B) + \frac{\varepsilon^2}{2}\mathrm{Tr}(B^2) + \mathcal{O}(\varepsilon^3)$
(`Eq. STS Jacobian 3`–`4`). -/
theorem det_one_add_smul_add_sq_isBigO {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) : (fun ε : ℝ ↦ (1 + ε • B + (ε ^ 2 / 2) • B ^ 2).det -
      ((1 + ε • B).det + (ε ^ 2 / 2) * (B ^ 2).trace)) =O[𝓝 (0 : ℝ)] (fun ε ↦ ε ^ 3) := by
  let A : Matrix n n ℝ[X] := 1 + (Polynomial.X : ℝ[X]) • B.map Polynomial.C
  let B2 : Matrix n n ℝ[X] := (B ^ 2).map Polynomial.C
  let c2 : ℝ[X] := Polynomial.C (1 / 2 : ℝ) * Polynomial.X ^ 2
  let E : Matrix n n ℝ[X] := c2 • B2
  let P : ℝ[X] := (A + E).det -
    (A.det + Polynomial.C ((1 / 2 : ℝ) * (B ^ 2).trace) * Polynomial.X ^ 2)
  let D := (Matrix.detRowAlternating : (n → ℝ[X]) [⋀^n]→ₗ[ℝ[X]] ℝ[X])
  have hdetAE : (A + E).det = ∑ s : Finset n, D (s.piecewise E.row A.row) := by
    change D (fun i ↦ A i + E i) = _
    rw [show (fun i ↦ A i + E i) = (fun i ↦ E i) + (fun i ↦ A i) from by ext i j; simp [add_comm]]
    exact D.map_add_univ _ _
  have hpiece : ∀ s : Finset n,
      D (s.piecewise E.row A.row) = c2 ^ s.card * D (s.piecewise B2.row A.row) := fun s ↦ by
    rw [show s.piecewise E.row A.row = fun i ↦ (if i ∈ s then c2 else 1) •
        s.piecewise B2.row A.row i from funext fun i ↦ by
      ext j; simp only [Finset.piecewise, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp [E],
      D.map_smul_univ, smul_eq_mul]
    simp only [Finset.prod_ite_mem, Finset.univ_inter, Finset.prod_const]
  have hsum0 :
      ∑ i : n, (D (({i} : Finset n).piecewise B2.row A.row)).coeff 0 = (B ^ 2).trace := by
    rw [Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hmap : (Polynomial.evalRingHom 0).mapMatrix
        (Matrix.of (({i} : Finset n).piecewise B2.row A.row)) =
        Matrix.updateRow 1 i ((B ^ 2) i) := by
      ext r c; simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.of_apply,
        Finset.piecewise, Finset.mem_singleton]
      split_ifs with hr
      · subst hr; simp [B2, Matrix.updateRow_self]
      · rw [Matrix.updateRow_ne hr]; by_cases hrc : r = c <;> simp [A, hrc, Matrix.one_apply]
    rw [Polynomial.coeff_zero_eq_eval_zero]
    change (Polynomial.evalRingHom 0)
      (Matrix.det (Matrix.of (({i} : Finset n).piecewise B2.row A.row))) = _
    rw [RingHom.map_det, hmap, det_updateRow_one]; rfl
  have hc_lt : ∀ k < 3, P.coeff k = 0 := fun k hk ↦ by
    have hterm : ∀ s : Finset n, (D (s.piecewise E.row A.row)).coeff k =
        (if s.card = 0 then A.det.coeff k else 0) +
          (if s.card = 1 then (c2 * D (s.piecewise B2.row A.row)).coeff k else 0) := fun s ↦ by
      rcases Nat.lt_trichotomy s.card 1 with hc0 | hc1 | hc2
      · have hs : s = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hs; simp [Finset.piecewise_empty]; rfl
      · simp [hc1, hpiece s]
      · have hexp : c2 ^ s.card = Polynomial.X ^ 3 *
            (Polynomial.C (1 / 2 : ℝ) ^ s.card * Polynomial.X ^ (2 * s.card - 3)) := by
          dsimp [c2]; rw [mul_pow, mul_left_comm]; congr 1
          rw [← pow_add, ← pow_mul]; congr 1; omega
        simp only [show s.card ≠ 0 by omega, ↓reduceIte, show s.card ≠ 1 by omega, zero_add,
          hpiece s, hexp, mul_assoc, Polynomial.coeff_X_pow_mul', show ¬(3 ≤ k) by omega]
    dsimp only [P]; rw [Polynomial.coeff_sub, Polynomial.coeff_add, hdetAE,
      Polynomial.finsetSum_coeff]
    simp_rw [hterm, Finset.sum_add_distrib]
    rw [show ∑ s : Finset n, (if s.card = 0 then A.det.coeff k else 0) = A.det.coeff k from by
        rw [← Finset.sum_filter, show Finset.univ.filter (fun s : Finset n ↦ s.card = 0) = {∅}
          from by ext s; simp [Finset.card_eq_zero], Finset.sum_singleton],
      show ∑ s : Finset n, (if s.card = 1 then (c2 * D (s.piecewise B2.row A.row)).coeff k else 0)
          = (Polynomial.X ^ 2 * (Polynomial.C (1 / 2 : ℝ) *
            ∑ i : n, D (({i} : Finset n).piecewise B2.row A.row))).coeff k from by
        rw [← Finset.sum_filter, show Finset.univ.filter (fun s : Finset n ↦ s.card = 1) =
            Finset.image (fun i : n ↦ ({i} : Finset n)) Finset.univ from by
          ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.card_eq_one]
          exact ⟨fun ⟨a, ha⟩ ↦ ⟨a, by subst ha; rfl⟩, fun ⟨a, ha⟩ ↦ ⟨a, by subst ha; rfl⟩⟩,
          Finset.sum_image (fun _ _ _ _ h ↦ by simpa using h), ← Polynomial.finsetSum_coeff,
          Finset.mul_sum, Finset.mul_sum]
        exact congrArg (fun p : ℝ[X] ↦ p.coeff k)
          (Finset.sum_congr rfl fun i _ ↦ by dsimp only [c2]; ring),
      mul_comm (Polynomial.C ((1 / 2 : ℝ) * (B ^ 2).trace))]
    interval_cases k
    · simp
    · simp [Polynomial.coeff_X_pow_mul']
    · simp [Polynomial.coeff_X_pow_mul', hsum0]
  have hP3 : P = P.divX.divX.divX * Polynomial.X ^ 3 := by
    have hp := poly_split_three P
    rw [hc_lt 0 (by omega), hc_lt 1 (by omega), hc_lt 2 (by omega)] at hp; simpa using hp
  have hfn : (fun ε : ℝ ↦ (1 + ε • B + (ε ^ 2 / 2) • B ^ 2).det -
        ((1 + ε • B).det + (ε ^ 2 / 2) * (B ^ 2).trace)) =
      fun ε : ℝ ↦ ε ^ 3 * P.divX.divX.divX.eval ε := funext fun ε ↦ by
    have hev : P.eval ε = (1 + ε • B + (ε ^ 2 / 2) • B ^ 2).det -
        ((1 + ε • B).det + (ε ^ 2 / 2) * (B ^ 2).trace) := by
      dsimp only [P]; rw [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, ← Polynomial.coe_evalRingHom,
        RingHom.map_det, RingHom.map_det,
        show (Polynomial.evalRingHom ε).mapMatrix (A + E) =
          (Polynomial.evalRingHom ε).mapMatrix A + (Polynomial.evalRingHom ε).mapMatrix E from by
            ext i j; simp,
        show (Polynomial.evalRingHom ε).mapMatrix A = 1 + ε • B from by
          ext i j; by_cases hij : i = j <;> simp [A, hij] <;> ring,
        show (Polynomial.evalRingHom ε).mapMatrix E = (ε ^ 2 / 2) • B ^ 2 from by
          ext i j; simp [E, B2, c2]; ring]; ring
    rw [← hev]; conv_lhs => rw [hP3]
    rw [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
  rw [hfn]; exact isBigO_mul_pow_three_of_continuous (Polynomial.continuous _)

/-- Comparison between $\det(I + \varepsilon B + \frac{\varepsilon^2}{2}B^2)$ and
$\det(\exp(\varepsilon B))$ to order $\varepsilon^3$ (`Eq. STS Jacobian 2`–`4`). -/
theorem det_one_add_smul_sub_det_exp_isBigO {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℝ) : (fun ε : ℝ ↦
      (1 + ε • B + (ε ^ 2 / 2) • B ^ 2).det - Matrix.det (NormedSpace.exp (ε • B))) =O[𝓝 0]
      (fun ε ↦ ε ^ 3) := by
  have hdecomp : (fun ε : ℝ ↦
      (1 + ε • B + (ε ^ 2 / 2) • B ^ 2).det - Matrix.det (NormedSpace.exp (ε • B))) =
      fun ε ↦ ((1 + ε • B + (ε ^ 2 / 2) • B ^ 2).det -
        ((1 + ε • B).det + (ε ^ 2 / 2) * (B ^ 2).trace)) + ((1 + ε • B).det -
          (1 + ε * B.trace + (ε ^ 2 / 2) * (B.trace ^ 2 - (B ^ 2).trace))) -
        (Matrix.det (NormedSpace.exp (ε • B)) -
          (1 + ε * B.trace + (ε ^ 2 / 2) * B.trace ^ 2)) := funext fun ε ↦ by ring
  rw [hdecomp]
  exact ((det_one_add_smul_add_sq_isBigO B).add (det_one_add_smul_isBigO B)).sub
    (det_exp_smul_taylor_two_isBigO B)

/-- $\gamma$-discretized SDE-to-noise map $\Phi_N : \mathbb{R}^N \to \mathbb{R}^N$
(`Eq. STS Jacobian 6`). -/
def discreteNoiseMap
    (μ σ : ℝ → ℝ → ℝ) (γ X₀ : ℝ) (t : ℕ → ℝ) (N : ℕ) (X : Fin N → ℝ) : Fin N → ℝ := fun i ↦
  let xPrev := if i.1 = 0 then X₀ else X ⟨i.1 - 1, by omega⟩
  let dt := t (i.1 + 1) - t i.1
  (X i - xPrev - γ * μ (X i) (t (i.1 + 1)) * dt - (1 - γ) * μ xPrev (t i.1) * dt) /
    σ (X i) (t (i.1 + 1))

theorem discreteNoiseMap_def
    (μ σ : ℝ → ℝ → ℝ) (γ X₀ : ℝ) (t : ℕ → ℝ) (N : ℕ) (X : Fin N → ℝ) :
    discreteNoiseMap μ σ γ X₀ t N X = fun i ↦
      let xPrev := if i.1 = 0 then X₀ else X ⟨i.1 - 1, by omega⟩
      let dt := t (i.1 + 1) - t i.1
      (X i - xPrev - γ * μ (X i) (t (i.1 + 1)) * dt - (1 - γ) * μ xPrev (t i.1) * dt) /
        σ (X i) (t (i.1 + 1)) := funext fun i ↦ by rw [discreteNoiseMap]

@[simp, grind =] theorem discreteNoiseMap_apply
    (μ σ : ℝ → ℝ → ℝ) (γ X₀ : ℝ) (t : ℕ → ℝ) (N : ℕ) (X : Fin N → ℝ) (i : Fin N) :
    discreteNoiseMap μ σ γ X₀ t N X i =
      let xPrev := if i.1 = 0 then X₀ else X ⟨i.1 - 1, by omega⟩
      let dt := t (i.1 + 1) - t i.1
      (X i - xPrev - γ * μ (X i) (t (i.1 + 1)) * dt - (1 - γ) * μ xPrev (t i.1) * dt) /
        σ (X i) (t (i.1 + 1)) := by rw [discreteNoiseMap]

/-- Jacobian matrix $J_{i,j} = (\partial_j \Phi_N)_i(X)$ of `discreteNoiseMap`. -/
def discreteNoiseJacobian
    (μ σ : ℝ → ℝ → ℝ) (γ X₀ : ℝ) (t : ℕ → ℝ) (N : ℕ) (X : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun i j ↦ fderiv ℝ (discreteNoiseMap μ σ γ X₀ t N) X (Pi.single j 1) i

theorem discreteNoiseJacobian_def
    (μ σ : ℝ → ℝ → ℝ) (γ X₀ : ℝ) (t : ℕ → ℝ) (N : ℕ) (X : Fin N → ℝ) :
    discreteNoiseJacobian μ σ γ X₀ t N X =
      fun i j ↦ fderiv ℝ (discreteNoiseMap μ σ γ X₀ t N) X (Pi.single j 1) i := by
  ext i j; rw [discreteNoiseJacobian]

@[simp, grind =] theorem discreteNoiseJacobian_apply
    (μ σ : ℝ → ℝ → ℝ) (γ X₀ : ℝ) (t : ℕ → ℝ) (N : ℕ) (X : Fin N → ℝ) (i j : Fin N) :
    discreteNoiseJacobian μ σ γ X₀ t N X i j =
      fderiv ℝ (discreteNoiseMap μ σ γ X₀ t N) X (Pi.single j 1) i := by
  rw [discreteNoiseJacobian]

private lemma hasFDerivAt_discreteNoiseMap
    {μ σ dμ dσ : ℝ → ℝ → ℝ} {γ X₀ : ℝ} {t : ℕ → ℝ} {N : ℕ} {X : Fin N → ℝ}
    (hμ : ∀ i : Fin N, HasDerivAt (fun x ↦ μ x (t (i.1 + 1))) (dμ (X i) (t (i.1 + 1))) (X i))
    (hμPrev : ∀ i : Fin N, i.1 ≠ 0 → HasDerivAt (fun x ↦ μ x (t i.1))
      (dμ (X ⟨i.1 - 1, by omega⟩) (t i.1)) (X ⟨i.1 - 1, by omega⟩))
    (hσ : ∀ i : Fin N, HasDerivAt (fun x ↦ σ x (t (i.1 + 1))) (dσ (X i) (t (i.1 + 1))) (X i))
    (hσ_ne : ∀ i : Fin N, σ (X i) (t (i.1 + 1)) ≠ 0) :
    HasFDerivAt (discreteNoiseMap μ σ γ X₀ t N) (ContinuousLinearMap.pi fun i ↦
      let dt := t (i.1 + 1) - t i.1
      let xPrev := if i.1 = 0 then X₀ else X ⟨i.1 - 1, by omega⟩
      let num := X i - xPrev - γ * μ (X i) (t (i.1 + 1)) * dt - (1 - γ) * μ xPrev (t i.1) * dt
      let s := σ (X i) (t (i.1 + 1))
      let ddiag :=
        ((1 - γ * dμ (X i) (t (i.1 + 1)) * dt) * s - num * dσ (X i) (t (i.1 + 1))) / s ^ 2
      let dprev : ℝ := if i.1 = 0 then 0
        else -((1 + (1 - γ) * dμ (X ⟨i.1 - 1, by omega⟩) (t i.1) * dt) / s)
      ddiag • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i +
        if i.1 = 0 then 0
        else dprev • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ)
          ⟨i.1 - 1, by omega⟩) X := by
  rw [hasFDerivAt_pi]; intro i; simp_rw [discreteNoiseMap_apply]
  let dt := t (i.1 + 1) - t i.1; have hs := hσ_ne i
  have hpi := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).hasFDerivAt (x := X)
  have hμi := (hμ i).comp_hasFDerivAt X hpi; have hσi := (hσ i).comp_hasFDerivAt X hpi
  by_cases hi : i.1 = 0
  · simp only [hi, ↓reduceIte]
    have hnum := ((hpi.sub (hasFDerivAt_const X₀ X)).sub ((hμi.const_mul γ).mul_const dt)).sub
      (hasFDerivAt_const ((1 - γ) * μ X₀ (t i.1) * dt) X)
    convert hnum.fun_mul ((hasFDerivAt_inv hs).comp X hσi) using 1
    · ext Y; simp [div_eq_mul_inv, hi, dt]
    · ext v; simp only [add_apply, smul_apply, sub_apply, Pi.sub_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, smul_eq_mul, zero_apply,
        add_zero, hi, dt]; field_simp [hs]; ring
  · simp only [hi, ↓reduceIte]
    have hprev := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ)
      ⟨i.1 - 1, by omega⟩).hasFDerivAt (x := X)
    have hnum := ((hpi.sub hprev).sub ((hμi.const_mul γ).mul_const dt)).sub
      ((((hμPrev i hi).comp_hasFDerivAt X hprev).const_mul (1 - γ)).mul_const dt)
    convert hnum.fun_mul ((hasFDerivAt_inv hs).comp X hσi) using 1
    · ext Y; simp [div_eq_mul_inv, dt]
    · ext v; simp only [add_apply, smul_apply, sub_apply, Pi.sub_apply,
        ContinuousLinearMap.proj_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.toSpanSingleton_apply, Function.comp_apply, smul_eq_mul, dt]
      field_simp [hs]; ring

/-- The Jacobian matrix of `discreteNoiseMap` is lower triangular (`Eq. STS Jacobian 7`). -/
theorem isLowerTriangular_discreteNoiseJacobian
    {μ σ dμ dσ : ℝ → ℝ → ℝ} {γ X₀ : ℝ} {t : ℕ → ℝ} {N : ℕ} {X : Fin N → ℝ}
    (hμ : ∀ i : Fin N, HasDerivAt (fun x ↦ μ x (t (i.1 + 1))) (dμ (X i) (t (i.1 + 1))) (X i))
    (hμPrev : ∀ i : Fin N, i.1 ≠ 0 → HasDerivAt (fun x ↦ μ x (t i.1))
      (dμ (X ⟨i.1 - 1, by omega⟩) (t i.1)) (X ⟨i.1 - 1, by omega⟩))
    (hσ : ∀ i : Fin N, HasDerivAt (fun x ↦ σ x (t (i.1 + 1))) (dσ (X i) (t (i.1 + 1))) (X i))
    (hσ_ne : ∀ i : Fin N, σ (X i) (t (i.1 + 1)) ≠ 0) :
    (discreteNoiseJacobian μ σ γ X₀ t N X).IsLowerTriangular := by
  intro i j hij; have hij' : i < j := hij
  rw [discreteNoiseJacobian_apply, (hasFDerivAt_discreteNoiseMap hμ hμPrev hσ hσ_ne).fderiv]
  simp only [ContinuousLinearMap.pi_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Pi.single_eq_of_ne (ne_of_lt hij'), mul_zero, zero_add]
  split_ifs with hi
  · simp [zero_apply]
  · simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hprev_ne : (⟨i.1 - 1, by omega⟩ : Fin N) ≠ j := fun h ↦ by
      have := Fin.lt_def.mp hij'; have := congrArg Fin.val h; dsimp at this; omega
    simp [Pi.single_eq_of_ne hprev_ne]

/-- Exact finite-$N$ determinant of the Jacobian of `discreteNoiseMap`
(`Eq. STS Jacobian 6`–`7`). -/
theorem det_fderiv_discreteNoiseMap
    {μ σ dμ dσ : ℝ → ℝ → ℝ} {γ X₀ : ℝ} {t : ℕ → ℝ} {N : ℕ} {X : Fin N → ℝ}
    (hμ : ∀ i : Fin N, HasDerivAt (fun x ↦ μ x (t (i.1 + 1))) (dμ (X i) (t (i.1 + 1))) (X i))
    (hμPrev : ∀ i : Fin N, i.1 ≠ 0 → HasDerivAt (fun x ↦ μ x (t i.1))
      (dμ (X ⟨i.1 - 1, by omega⟩) (t i.1)) (X ⟨i.1 - 1, by omega⟩))
    (hσ : ∀ i : Fin N, HasDerivAt (fun x ↦ σ x (t (i.1 + 1))) (dσ (X i) (t (i.1 + 1))) (X i))
    (hσ_ne : ∀ i : Fin N, σ (X i) (t (i.1 + 1)) ≠ 0) :
    (discreteNoiseJacobian μ σ γ X₀ t N X).det = ∏ i : Fin N, (σ (X i) (t (i.1 + 1)))⁻¹ *
      (1 - γ * dμ (X i) (t (i.1 + 1)) * (t (i.1 + 1) - t i.1) -
        (dσ (X i) (t (i.1 + 1)) / σ (X i) (t (i.1 + 1))) *
          (X i - (if i.1 = 0 then X₀ else X ⟨i.1 - 1, by omega⟩) -
            γ * μ (X i) (t (i.1 + 1)) * (t (i.1 + 1) - t i.1) -
            (1 - γ) * μ (if i.1 = 0 then X₀ else X ⟨i.1 - 1, by omega⟩) (t i.1) *
              (t (i.1 + 1) - t i.1))) := by
  rw [Matrix.det_of_isLowerTriangular _
    (isLowerTriangular_discreteNoiseJacobian hμ hμPrev hσ hσ_ne)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [discreteNoiseJacobian_apply, (hasFDerivAt_discreteNoiseMap hμ hμPrev hσ hσ_ne).fderiv]
  simp only [ContinuousLinearMap.pi_apply, add_apply, smul_apply, ContinuousLinearMap.proj_apply,
    smul_eq_mul, Pi.single_eq_same]
  have hs := hσ_ne i
  split_ifs with hi
  · simp only [zero_apply, add_zero]; field_simp [hs]
  · simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have hprev_ne : (⟨i.1 - 1, by omega⟩ : Fin N) ≠ i := fun h ↦ by
      have := congrArg Fin.val h; dsimp at this; omega
    rw [Pi.single_eq_of_ne hprev_ne]; field_simp [hs]; ring

/-- Uniform time grid on $[t_0, t_f]$ with $N$ steps. -/
def uniformGrid (t₀ t_f : ℝ) (N k : ℕ) : ℝ := t₀ + (k : ℝ) * ((t_f - t₀) / N)

theorem uniformGrid_def (t₀ t_f : ℝ) (N k : ℕ) :
    uniformGrid t₀ t_f N k = t₀ + (k : ℝ) * ((t_f - t₀) / N) := by rw [uniformGrid]

@[simp, grind =] theorem uniformGrid_apply (t₀ t_f : ℝ) (N k : ℕ) :
    uniformGrid t₀ t_f N k = t₀ + (k : ℝ) * ((t_f - t₀) / N) := by rw [uniformGrid]

private lemma uniformGrid_mem_Icc {t₀ t_f : ℝ} (ht : t₀ ≤ t_f) {N k : ℕ} (hN : 0 < N)
    (hk : k ≤ N) : uniformGrid t₀ t_f N k ∈ Set.Icc t₀ t_f := by
  have hτ : 0 ≤ t_f - t₀ := sub_nonneg.mpr ht
  have hkn : (k : ℝ) / N ≤ 1 := (div_le_one (Nat.cast_pos.mpr hN)).mpr (Nat.cast_le.mpr hk)
  refine ⟨by simp only [uniformGrid]; exact le_add_of_nonneg_right (by positivity), ?_⟩
  simp only [uniformGrid]; rw [mul_div_assoc', mul_div_right_comm]; nlinarith

private lemma uniformGrid_succ_sub (t₀ t_f : ℝ) (N k : ℕ) :
    uniformGrid t₀ t_f N (k + 1) - uniformGrid t₀ t_f N k = (t_f - t₀) / N := by
  simp only [uniformGrid, Nat.cast_add, Nat.cast_one]; ring

private lemma abs_log_one_add_sub_le_two_sq {u : ℝ} (hu : |u| ≤ 1 / 2) :
    |Real.log (1 + u) - u| ≤ 2 * u ^ 2 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -u)
    (by simpa [abs_neg] using hu.trans_lt (by norm_num)) 1
  simp only [Finset.sum_range_one, pow_one, Nat.cast_zero, zero_add, div_one, sub_neg_eq_add,
    abs_neg] at h
  calc |Real.log (1 + u) - u| = |-u + Real.log (1 + u)| := by ring_nf
    _ ≤ |u| ^ 2 / (1 - |u|) := h
    _ ≤ u ^ 2 / (1 / 2) := by
        rw [sq_abs]; exact div_le_div_of_nonneg_left (sq_nonneg u) (by norm_num) (by linarith)
    _ = 2 * u ^ 2 := by ring

private lemma tendsto_riemannSum_left {t₀ t_f : ℝ} (ht : t₀ < t_f) {g : ℝ → ℝ}
    (hg : ContinuousOn g (Set.Icc t₀ t_f)) :
    Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ((t_f - t₀) / N) * g (uniformGrid t₀ t_f N k))
      atTop (𝓝 (∫ t in t₀..t_f, g t)) := by
  rw [Metric.tendsto_atTop]; intro ε hε; have hτ : 0 < t_f - t₀ := sub_pos.mpr ht
  obtain ⟨δ, hδ, hucδ⟩ := (Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hg)) (ε / (2 * (t_f - t₀))) (by positivity)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((t_f - t₀) / δ)
  refine ⟨max N₀ 1, fun N hN ↦ ?_⟩
  have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
  have hdt_lt : (t_f - t₀) / N < δ := (div_lt_comm₀ hδ (Nat.cast_pos.mpr hNpos)).mp
    (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN)))
  have hint_eq : ∫ t in t₀..t_f, g t = ∑ k ∈ Finset.range N,
      ∫ t in uniformGrid t₀ t_f N k..uniformGrid t₀ t_f N (k + 1), g t := by
    have h0 : uniformGrid t₀ t_f N 0 = t₀ := by simp [uniformGrid]
    have hN' : uniformGrid t₀ t_f N N = t_f := by
      simp only [uniformGrid]; field_simp [(Nat.cast_pos.mpr hNpos).ne']; ring
    have hs := (intervalIntegral.sum_integral_adjacent_intervals (μ := volume) fun k hk ↦
      (hg.mono (Set.uIcc_subset_Icc (uniformGrid_mem_Icc ht.le hNpos hk.le)
        (uniformGrid_mem_Icc ht.le hNpos hk))).intervalIntegrable).symm
    rwa [h0, hN'] at hs
  rw [Real.dist_eq, show ∑ k ∈ Finset.range N, ((t_f - t₀) / N) * g (uniformGrid t₀ t_f N k) =
      ∑ k ∈ Finset.range N, ∫ _ in uniformGrid t₀ t_f N k..uniformGrid t₀ t_f N (k + 1),
        g (uniformGrid t₀ t_f N k) from Finset.sum_congr rfl fun k _ ↦ by
      rw [intervalIntegral.integral_const, smul_eq_mul, uniformGrid_succ_sub],
    hint_eq, ← Finset.sum_sub_distrib]
  have hterm : ∀ k ∈ Finset.range N,
      |(∫ _ in uniformGrid t₀ t_f N k..uniformGrid t₀ t_f N (k + 1), g (uniformGrid t₀ t_f N k)) -
        ∫ t in uniformGrid t₀ t_f N k..uniformGrid t₀ t_f N (k + 1), g t| ≤
      (ε / (2 * (t_f - t₀))) * ((t_f - t₀) / N) := fun k hk ↦ by
    have hkN := Finset.mem_range.mp hk
    have ha := uniformGrid_mem_Icc ht.le hNpos hkN.le
    have hb := uniformGrid_mem_Icc ht.le hNpos hkN
    have hle : uniformGrid t₀ t_f N k ≤ uniformGrid t₀ t_f N (k + 1) := by
      simp only [uniformGrid]; gcongr; exact Nat.le_succ k
    rw [← intervalIntegral.integral_sub intervalIntegrable_const ((hg.mono
      (Set.uIcc_of_le hle ▸ Set.Icc_subset_Icc ha.1 hb.2)).intervalIntegrable)]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := uniformGrid t₀ t_f N k)
      (b := uniformGrid t₀ t_f N (k + 1)) (C := ε / (2 * (t_f - t₀))) fun t htI ↦ by
        rw [Set.uIoc_of_le hle] at htI; rw [Real.norm_eq_abs, ← Real.dist_eq]
        refine (hucδ _ ha _ ⟨le_trans ha.1 htI.1.le, le_trans htI.2 hb.2⟩ ?_).le
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr htI.1), neg_sub]
        exact lt_of_le_of_lt (by linarith [htI.2, uniformGrid_succ_sub t₀ t_f N k]) hdt_lt
    rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hle), uniformGrid_succ_sub] at hbd
  calc |∑ k ∈ Finset.range N, _|
      ≤ ∑ _ ∈ Finset.range N, (ε / (2 * (t_f - t₀))) * ((t_f - t₀) / N) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm)
    _ = ε / 2 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    _ < ε := half_lt_self hε

private lemma tendsto_prod_one_add_mul_div_exp_integral
    {t₀ t_f : ℝ} (ht : t₀ < t_f) {g : ℝ → ℝ} (hg : ContinuousOn g (Set.Icc t₀ t_f))
    (a : ℕ → ℕ → ℝ)
    (ha : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ k < N, |a N k - g (uniformGrid t₀ t_f N k)| ≤ ε) :
    Tendsto (fun N : ℕ ↦ ∏ k ∈ Finset.range N, (1 + ((t_f - t₀) / N) * a N k)) atTop
      (𝓝 (Real.exp (∫ t in t₀..t_f, g t))) := by
  have hτ : 0 < t_f - t₀ := sub_pos.mpr ht
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set M := max M₀ 0 + 1; have hMpos : 0 < M := by positivity
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * (t_f - t₀) * M)
  have hu_bd : ∀ᶠ N : ℕ in atTop, 0 < N ∧ (∀ k < N, |a N k| ≤ M) ∧
      (∀ k < N, |((t_f - t₀) / N) * a N k| ≤ 1 / 2) := by
    filter_upwards [ha 1 one_pos, eventually_ge_atTop (max N₀ 1)] with N hNa hN
    have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
    have hNa_bd : ∀ k < N, |a N k| ≤ M := fun k hk ↦ by
      have hgk : |g (uniformGrid t₀ t_f N k)| ≤ M₀ := by
        simpa [Real.norm_eq_abs] using hM₀ _ (uniformGrid_mem_Icc ht.le hNpos hk.le)
      have := abs_sub_le_iff.mp (hNa k hk); have := abs_le.mp hgk
      exact abs_le.mpr ⟨by linarith [le_max_left M₀ 0], by linarith [le_max_left M₀ 0]⟩
    refine ⟨hNpos, hNa_bd, fun k hk ↦ ?_⟩
    rw [abs_mul, abs_of_pos (div_pos hτ (Nat.cast_pos.mpr hNpos)), div_mul_eq_mul_div,
      div_le_div_iff₀ (Nat.cast_pos.mpr hNpos) two_pos]
    have h1 := hNa_bd k hk
    have h2 : 2 * (t_f - t₀) * M < N :=
      lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN))
    nlinarith
  have hsum_tendsto :
      Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, Real.log (1 + ((t_f - t₀) / N) * a N k))
        atTop (𝓝 (∫ t in t₀..t_f, g t)) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N₃, hN₃⟩ := exists_nat_gt (6 * ((t_f - t₀) * M) ^ 2 / ε)
    refine eventually_atTop.mp ?_
    filter_upwards [(tendsto_riemannSum_left ht hg).eventually (Metric.ball_mem_nhds _
      (by positivity : 0 < ε / 3)), ha (ε / (3 * (t_f - t₀))) (by positivity), hu_bd,
      eventually_ge_atTop N₃] with N hrie hNa ⟨hNpos, ha_bd, hNu⟩ hN3
    have hdt_pos : 0 < (t_f - t₀) / N := div_pos hτ (Nat.cast_pos.mpr hNpos)
    have hlog_err : |∑ k ∈ Finset.range N, Real.log (1 + ((t_f - t₀) / N) * a N k) -
        ∑ k ∈ Finset.range N, ((t_f - t₀) / N) * a N k| < ε / 3 := by
      rw [← Finset.sum_sub_distrib]
      have hsum_le : ∑ k ∈ Finset.range N, |Real.log (1 + ((t_f - t₀) / N) * a N k) -
          ((t_f - t₀) / N) * a N k| ≤ 2 * ((t_f - t₀) * M) ^ 2 / N := by
        calc ∑ k ∈ Finset.range N, |Real.log (1 + ((t_f - t₀) / N) * a N k) -
              ((t_f - t₀) / N) * a N k|
            ≤ ∑ _ ∈ Finset.range N, 2 * (((t_f - t₀) / N) * M) ^ 2 := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              refine (abs_log_one_add_sub_le_two_sq (hNu k (Finset.mem_range.mp hk))).trans ?_
              rw [mul_pow, mul_pow, ← sq_abs (a N k)]
              gcongr; exact ha_bd k (Finset.mem_range.mp hk)
          _ = 2 * ((t_f - t₀) * M) ^ 2 / N := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
      refine lt_of_le_of_lt ((Finset.abs_sum_le_sum_abs _ _).trans hsum_le) ?_
      rw [div_lt_comm₀ (Nat.cast_pos.mpr hNpos) (div_pos hε three_pos),
        show 2 * ((t_f - t₀) * M) ^ 2 / (ε / 3) = 6 * ((t_f - t₀) * M) ^ 2 / ε by ring]
      exact lt_of_lt_of_le hN₃ (Nat.cast_le.mpr hN3)
    have hdiff_err : |∑ k ∈ Finset.range N, ((t_f - t₀) / N) * a N k -
        ∑ k ∈ Finset.range N, ((t_f - t₀) / N) * g (uniformGrid t₀ t_f N k)| ≤ ε / 3 := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ k ∈ Finset.range N, (((t_f - t₀) / N) * a N k -
              ((t_f - t₀) / N) * g (uniformGrid t₀ t_f N k))|
          ≤ ∑ k ∈ Finset.range N, |((t_f - t₀) / N) * a N k -
              ((t_f - t₀) / N) * g (uniformGrid t₀ t_f N k)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _ ∈ Finset.range N, ((t_f - t₀) / N) * (ε / (3 * (t_f - t₀))) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              rw [← mul_sub, abs_mul, abs_of_pos hdt_pos]
              exact mul_le_mul_of_nonneg_left (hNa k (Finset.mem_range.mp hk)) hdt_pos.le
        _ = ε / 3 := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    rw [Real.dist_eq] at hrie ⊢
    linarith [abs_sub_le (∑ k ∈ Finset.range N, Real.log (1 + ((t_f - t₀) / N) * a N k))
      (∑ k ∈ Finset.range N, ((t_f - t₀) / N) * a N k) (∫ t in t₀..t_f, g t),
      abs_sub_le (∑ k ∈ Finset.range N, ((t_f - t₀) / N) * a N k)
        (∑ k ∈ Finset.range N, ((t_f - t₀) / N) * g (uniformGrid t₀ t_f N k))
        (∫ t in t₀..t_f, g t)]
  refine ((Real.continuous_exp.tendsto _).comp hsum_tendsto).congr' ?_
  filter_upwards [hu_bd] with N ⟨_, _, hNu⟩
  dsimp only [Function.comp_def]; rw [Real.exp_sum]
  exact Finset.prod_congr rfl fun k hk ↦
    Real.exp_log (by linarith [(abs_le.mp (hNu k (Finset.mem_range.mp hk))).1])

private lemma uniform_cont_osc {t₀ t_f : ℝ} {f : ℝ → ℝ} (hf : ContinuousOn f (Set.Icc t₀ t_f)) :
    ∀ ε > 0, ∃ δ > 0, ∀ s ∈ Set.Icc t₀ t_f, ∀ t ∈ Set.Icc t₀ t_f,
      |s - t| < δ → |f s - f t| ≤ ε := fun ε hε ↦ by
  obtain ⟨δ, hδ, h⟩ := (Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous hf)) ε hε
  exact ⟨δ, hδ, fun s hs t ht hst ↦ (h s hs t ht (by simpa [Real.dist_eq] using hst)).le⟩

/-- $C^1$-path continuum convergence of the normalized discrete Jacobian determinant of
`discreteNoiseMap` (`Eq. STS Jacobian 7`–`9`). -/
theorem tendsto_normalized_det_discreteNoiseMap
    {t₀ t_f γ : ℝ} (ht : t₀ < t_f) {X X' : ℝ → ℝ}
    (hX_deriv : ∀ t ∈ Set.Icc t₀ t_f, HasDerivWithinAt X (X' t) (Set.Icc t₀ t_f) t)
    (hX' : ContinuousOn X' (Set.Icc t₀ t_f)) {μ σ dμ dσ : ℝ → ℝ → ℝ}
    (hμ_deriv : ∀ t ∈ Set.Icc t₀ t_f, HasDerivAt (fun x ↦ μ x t) (dμ (X t) t) (X t))
    (hσ_deriv : ∀ t ∈ Set.Icc t₀ t_f, HasDerivAt (fun x ↦ σ x t) (dσ (X t) t) (X t))
    (hσ_ne : ∀ t ∈ Set.Icc t₀ t_f, σ (X t) t ≠ 0)
    (hμ_cont : Continuous (Function.uncurry μ)) (hσ_cont : Continuous (Function.uncurry σ))
    (hdμ_cont : Continuous (Function.uncurry dμ)) (hdσ_cont : Continuous (Function.uncurry dσ)) :
    Tendsto (fun N : ℕ ↦
        (∏ k : Fin N, σ (X (uniformGrid t₀ t_f N (k.1 + 1)))
          (uniformGrid t₀ t_f N (k.1 + 1))) *
        (discreteNoiseJacobian μ σ γ (X t₀) (uniformGrid t₀ t_f N) N
          (fun k ↦ X (uniformGrid t₀ t_f N (k.1 + 1)))).det)
      atTop (𝓝 (Real.exp (∫ t in t₀..t_f,
        (-γ * dμ (X t) t - (dσ (X t) t / σ (X t) t) * (X' t - μ (X t) t))))) := by
  have hX_cont : ContinuousOn X (Set.Icc t₀ t_f) := fun t htI ↦
    (hX_deriv t htI).continuousWithinAt
  have hτ : 0 < t_f - t₀ := sub_pos.mpr ht
  let f1 : ℝ → ℝ := fun t ↦ dμ (X t) t; let f2 : ℝ → ℝ := fun t ↦ dσ (X t) t / σ (X t) t
  let f3 : ℝ → ℝ := fun t ↦ μ (X t) t
  have hf1 : ContinuousOn f1 (Set.Icc t₀ t_f) :=
    hdμ_cont.comp_continuousOn (hX_cont.prodMk continuousOn_id)
  have hf2 : ContinuousOn f2 (Set.Icc t₀ t_f) :=
    (hdσ_cont.comp_continuousOn (hX_cont.prodMk continuousOn_id)).div
      (hσ_cont.comp_continuousOn (hX_cont.prodMk continuousOn_id)) hσ_ne
  have hf3 : ContinuousOn f3 (Set.Icc t₀ t_f) :=
    hμ_cont.comp_continuousOn (hX_cont.prodMk continuousOn_id)
  let g : ℝ → ℝ := fun t ↦ -γ * f1 t - f2 t * (X' t - f3 t)
  have hg : ContinuousOn g (Set.Icc t₀ t_f) :=
    (continuousOn_const.mul hf1).sub (hf2.mul (hX'.sub hf3))
  let a : ℕ → ℕ → ℝ := fun N k ↦ -γ * f1 (uniformGrid t₀ t_f N (k + 1)) -
    f2 (uniformGrid t₀ t_f N (k + 1)) *
      ((X (uniformGrid t₀ t_f N (k + 1)) - X (uniformGrid t₀ t_f N k)) / ((t_f - t₀) / N) -
        γ * f3 (uniformGrid t₀ t_f N (k + 1)) - (1 - γ) * f3 (uniformGrid t₀ t_f N k))
  have ha : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ k < N, |a N k - g (uniformGrid t₀ t_f N k)| ≤ ε := by
    intro ε hε
    obtain ⟨M2₀, hM2₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf2
    obtain ⟨M3₀, hM3₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hf3
    obtain ⟨M4₀, hM4₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hX'
    set M2 := max M2₀ 1; set M3 := max M3₀ 0; set M4 := max M4₀ 0
    set C := |γ| + M2 * (|γ| + 1) + (M4 + M3) + 1; have hCpos : 0 < C := by positivity
    obtain ⟨δ1, hδ1, huc1⟩ := uniform_cont_osc hf1 (ε / C) (by positivity)
    obtain ⟨δ2, hδ2, huc2⟩ := uniform_cont_osc hf2 (ε / C) (by positivity)
    obtain ⟨δ3, hδ3, huc3⟩ := uniform_cont_osc hf3 (ε / C) (by positivity)
    obtain ⟨δ4, hδ4, huc4⟩ := uniform_cont_osc hX' (ε / C) (by positivity)
    set δ := min (min δ1 δ2) (min δ3 δ4)
    have hδ : 0 < δ := lt_min (lt_min hδ1 hδ2) (lt_min hδ3 hδ4)
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((t_f - t₀) / δ)
    refine eventually_atTop.mpr ⟨max N₀ 1, fun N hN k hk ↦ ?_⟩
    have hNpos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
    have hdt_pos : 0 < (t_f - t₀) / N := div_pos hτ (Nat.cast_pos.mpr hNpos)
    have hdt_lt : (t_f - t₀) / N < δ := (div_lt_comm₀ hδ (Nat.cast_pos.mpr hNpos)).mp
      (lt_of_lt_of_le hN₀ (Nat.cast_le.mpr (le_trans (le_max_left _ _) hN)))
    set tk := uniformGrid t₀ t_f N k; set t1 := uniformGrid t₀ t_f N (k + 1)
    have hsl_t : t1 - tk = (t_f - t₀) / N := uniformGrid_succ_sub t₀ t_f N k
    have htk := uniformGrid_mem_Icc ht.le hNpos hk.le
    have ht1 := uniformGrid_mem_Icc ht.le hNpos hk
    have hsub : Set.Icc tk t1 ⊆ Set.Icc t₀ t_f := Set.Icc_subset_Icc htk.1 ht1.2
    obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope X X' (by linarith [hsl_t, hdt_pos])
      (hX_cont.mono hsub) (fun s hs ↦ (hX_deriv s (hsub (Set.Ioo_subset_Icc_self hs))).hasDerivAt
        (Icc_mem_nhds (lt_of_le_of_lt htk.1 hs.1) (lt_of_lt_of_le hs.2 ht1.2)))
    have hdt : |t1 - tk| < δ := by rw [hsl_t, abs_of_pos hdt_pos]; exact hdt_lt
    have hξd : |ξ - tk| < δ := by rw [abs_of_pos (sub_pos.mpr hξ.1)]; linarith [hξ.2]
    have h1 := huc1 t1 ht1 tk htk (lt_of_lt_of_le hdt ((min_le_left _ _).trans (min_le_left _ _)))
    have h2 := huc2 t1 ht1 tk htk
      (lt_of_lt_of_le hdt ((min_le_left _ _).trans (min_le_right _ _)))
    have h3 := huc3 t1 ht1 tk htk
      (lt_of_lt_of_le hdt ((min_le_right _ _).trans (min_le_left _ _)))
    have h4 := huc4 ξ (hsub (Set.Ioo_subset_Icc_self hξ)) tk htk
      (lt_of_lt_of_le hξd ((min_le_right _ _).trans (min_le_right _ _)))
    have hb2 : |f2 t1| ≤ M2 :=
      le_trans (by simpa [Real.norm_eq_abs] using hM2₀ t1 ht1) (le_max_left _ _)
    have hb3 : |f3 tk| ≤ M3 :=
      le_trans (by simpa [Real.norm_eq_abs] using hM3₀ tk htk) (le_max_left _ _)
    have hb4 : |X' tk| ≤ M4 :=
      le_trans (by simpa [Real.norm_eq_abs] using hM4₀ tk htk) (le_max_left _ _)
    have hsl : (X t1 - X tk) / ((t_f - t₀) / N) = X' ξ := by rw [← hsl_t]; exact hslope.symm
    have hident : a N k - g tk = (-γ) * (f1 t1 - f1 tk) - f2 t1 * (X' ξ - X' tk) +
        f2 t1 * (γ * (f3 t1 - f3 tk)) - (f2 t1 - f2 tk) * (X' tk - f3 tk) := by
      dsimp only [a, g, tk, t1]; dsimp only [tk, t1] at hsl; rw [hsl]; ring
    have htri : ∀ x y z w : ℝ, |x - y + z - w| ≤ |x| + |y| + |z| + |w| := fun x y z w ↦ by
      linarith [abs_sub (x - y + z) w, abs_add_le (x - y) z, abs_sub x y]
    calc |a N k - g tk|
        ≤ |(-γ) * (f1 t1 - f1 tk)| + |f2 t1 * (X' ξ - X' tk)| +
            |f2 t1 * (γ * (f3 t1 - f3 tk))| + |(f2 t1 - f2 tk) * (X' tk - f3 tk)| := by
          rw [hident]; exact htri _ _ _ _
      _ ≤ |γ| * (ε / C) + M2 * (ε / C) + M2 * (|γ| * (ε / C)) + (ε / C) * (M4 + M3) := by
          simp only [abs_mul, abs_neg]; gcongr
          exact (abs_sub (X' tk) (f3 tk)).trans (add_le_add hb4 hb3)
      _ = (|γ| + M2 * (|γ| + 1) + (M4 + M3)) * (ε / C) := by ring
      _ ≤ C * (ε / C) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = ε := mul_div_cancel₀ ε hCpos.ne'
  refine (tendsto_prod_one_add_mul_div_exp_integral ht hg a ha).congr'
    (eventually_atTop.mpr ⟨1, fun N hN ↦ ?_⟩)
  have hσ_ne_vec : ∀ i : Fin N,
      σ (X (uniformGrid t₀ t_f N (i.1 + 1))) (uniformGrid t₀ t_f N (i.1 + 1)) ≠ 0 := fun i ↦
    hσ_ne _ (uniformGrid_mem_Icc ht.le hN i.2)
  dsimp only
  rw [det_fderiv_discreteNoiseMap (fun i ↦ hμ_deriv _ (uniformGrid_mem_Icc ht.le hN i.2))
    (fun i hi ↦ by
      rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
      exact hμ_deriv _ (uniformGrid_mem_Icc ht.le hN (le_of_lt i.2)))
    (fun i ↦ hσ_deriv _ (uniformGrid_mem_Icc ht.le hN i.2)) hσ_ne_vec,
    ← Finset.prod_mul_distrib,
    ← Fin.prod_univ_eq_prod_range (fun k ↦ 1 + ((t_f - t₀) / N) * a N k) N]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have hs := hσ_ne_vec i
  have hdt_ne : (t_f - t₀) / N ≠ 0 := (div_pos hτ (Nat.cast_pos.mpr hN)).ne'
  have hprev : (if i.1 = 0 then X t₀ else X (uniformGrid t₀ t_f N (i.1 - 1 + 1))) =
      X (uniformGrid t₀ t_f N i.1) := by
    by_cases hi : i.1 = 0
    · simp [hi, uniformGrid]
    · simp [hi, Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)]
  rw [hprev, uniformGrid_succ_sub]; dsimp [a, f1, f2, f3]; field_simp [hs, hdt_ne]; ring

/-- **Note (`Eq. STS Jacobian 7`, `apssamp.tex:689-690`)**: For $\sigma(x, t) = \exp t$,
$\mu \equiv 0$, $X \equiv 0$, $t_0 = 0$, and $t_f = 1$, the continuum limit in
`tendsto_normalized_det_discreteNoiseMap` equals `1`, whereas including the spurious
$-\int_{t_0}^{t_f} \partial_t \ln \sigma \, dt$ term from `apssamp.tex:690` yields
$\exp(-1) \neq 1$. -/
theorem sts_jacobian_time_deriv_discrepancy (γ : ℝ) :
    Tendsto (fun N : ℕ ↦
        (∏ k : Fin N, Real.exp (uniformGrid 0 1 N (k.1 + 1))) *
        (discreteNoiseJacobian (fun _ _ ↦ 0) (fun _ t ↦ Real.exp t) γ 0
          (uniformGrid 0 1 N) N (fun _ ↦ 0)).det)
      atTop (𝓝 1) ∧
    Real.exp (∫ t in (0 : ℝ)..1,
      (-γ * 0 - (0 / Real.exp t) * (0 - 0) -
        deriv (fun s ↦ Real.log (Real.exp s)) t)) = Real.exp (-1) ∧
    Real.exp (-1 : ℝ) ≠ 1 := by
  refine ⟨?_, ?_, ne_of_lt (Real.exp_lt_one_iff.mpr (by norm_num))⟩
  · have h := tendsto_normalized_det_discreteNoiseMap (t₀ := 0) (t_f := 1) (γ := γ) zero_lt_one
      (X := fun _ ↦ 0) (X' := fun _ ↦ 0) (fun t _ ↦ hasDerivWithinAt_const t _ 0)
      continuousOn_const (μ := fun _ _ ↦ 0) (σ := fun _ t ↦ Real.exp t)
      (dμ := fun _ _ ↦ 0) (dσ := fun _ _ ↦ 0)
      (fun _ _ ↦ hasDerivAt_const _ _) (fun _ _ ↦ hasDerivAt_const _ _)
      (fun t _ ↦ Real.exp_ne_zero t) continuous_const
      (Real.continuous_exp.comp continuous_snd) continuous_const continuous_const
    simpa using h
  · simp [Real.log_exp]

/-- Time-independent-$\sigma_0$ Jacobian endpoint factor $\sigma_0(X(t_0)) / \sigma_0(X(t_f))$
(`Eq. STS Jacobian 8`–`9`). -/
theorem exp_sts_jacobian_endpoint_factor
    {t₀ t_f γ : ℝ} (ht : t₀ ≤ t_f) {X X' : ℝ → ℝ}
    (hX_deriv : ∀ t ∈ Set.Icc t₀ t_f, HasDerivAt X (X' t) t)
    (hX' : ContinuousOn X' (Set.Icc t₀ t_f)) {μ dμ : ℝ → ℝ → ℝ} {σ₀ σ₀' : ℝ → ℝ}
    (hσ₀_deriv : ∀ x, HasDerivAt σ₀ (σ₀' x) x) (hσ₀_pos : ∀ t ∈ Set.Icc t₀ t_f, 0 < σ₀ (X t))
    (hσ₀'_cont : Continuous σ₀') (hμ_cont : Continuous (Function.uncurry μ))
    (hdμ_cont : Continuous (Function.uncurry dμ)) :
    Real.exp (∫ t in t₀..t_f,
      (-γ * dμ (X t) t + γ * μ (X t) t * (σ₀' (X t) / σ₀ (X t)) -
        X' t * (σ₀' (X t) / σ₀ (X t)))) = (σ₀ (X t₀) / σ₀ (X t_f)) *
      Real.exp (-γ * ∫ t in t₀..t_f,
        σ₀ (X t) * ((dμ (X t) t * σ₀ (X t) - μ (X t) t * σ₀' (X t)) / σ₀ (X t) ^ 2)) := by
  have hX_cont : ContinuousOn X (Set.Icc t₀ t_f) := fun t htI ↦
    (hX_deriv t htI).continuousAt.continuousWithinAt
  have hσ₀_cont : Continuous σ₀ :=
    continuous_iff_continuousAt.mpr fun x ↦ (hσ₀_deriv x).continuousAt
  have hσ_ne : ∀ t ∈ Set.Icc t₀ t_f, σ₀ (X t) ≠ 0 := fun t htI ↦ (hσ₀_pos t htI).ne'
  have h1_int : IntervalIntegrable
      (fun t ↦ -γ * dμ (X t) t + γ * μ (X t) t * (σ₀' (X t) / σ₀ (X t))) volume t₀ t_f :=
    ContinuousOn.intervalIntegrable_of_Icc ht
      ((continuousOn_const.mul (hdμ_cont.comp_continuousOn (hX_cont.prodMk continuousOn_id))).add
        ((continuousOn_const.mul (hμ_cont.comp_continuousOn (hX_cont.prodMk continuousOn_id))).mul
          ((hσ₀'_cont.comp_continuousOn hX_cont).div
            (hσ₀_cont.comp_continuousOn hX_cont) hσ_ne)))
  have h2_int : IntervalIntegrable (fun t ↦ X' t * (σ₀' (X t) / σ₀ (X t))) volume t₀ t_f :=
    ContinuousOn.intervalIntegrable_of_Icc ht (hX'.mul
      ((hσ₀'_cont.comp_continuousOn hX_cont).div (hσ₀_cont.comp_continuousOn hX_cont) hσ_ne))
  have hftc : ∫ t in t₀..t_f, X' t * (σ₀' (X t) / σ₀ (X t)) =
      Real.log (σ₀ (X t_f)) - Real.log (σ₀ (X t₀)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ Real.log (σ₀ (X t))) (fun t htI ↦ ?_) h2_int
    have ht_mem : t ∈ Set.Icc t₀ t_f := by rwa [Set.uIcc_of_le ht] at htI
    simpa [Function.comp_def, mul_div_assoc', mul_comm (σ₀' (X t))] using
      ((hσ₀_deriv (X t)).comp t (hX_deriv t ht_mem)).log (hσ_ne t ht_mem)
  have hcongr : ∫ t in t₀..t_f, (-γ * dμ (X t) t + γ * μ (X t) t * (σ₀' (X t) / σ₀ (X t))) =
      -γ * ∫ t in t₀..t_f,
        σ₀ (X t) * ((dμ (X t) t * σ₀ (X t) - μ (X t) t * σ₀' (X t)) / σ₀ (X t) ^ 2) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t htI ↦ ?_
    rw [Set.uIcc_of_le ht] at htI; field_simp [hσ_ne t htI]; ring
  rw [intervalIntegral.integral_sub h1_int h2_int, hftc, hcongr, sub_eq_add_neg, Real.exp_add,
    mul_comm (Real.exp _)]
  congr 1; rw [neg_sub, Real.exp_sub, Real.exp_log (hσ₀_pos t₀ (Set.left_mem_Icc.mpr ht)),
    Real.exp_log (hσ₀_pos t_f (Set.right_mem_Icc.mpr ht))]

/-! ### Section 3.1: GIDP Lagrangian, Hamiltonian, OM, and MSRJD Functionals -/

/-- Canonical conjugate momentum $\partial \mathcal{L}_\eta / \partial \dot{X} = i p$
(`Eq. STS path integral 8`). -/
theorem hasDerivAt_gidpLagrangian_xdot (Kη : ℝ → ℂ) (γ μ σ dμ dσ xdot p : ℝ) :
    HasDerivAt (fun v : ℝ ↦ gidpLagrangian Kη γ μ σ dμ dσ v p) (Complex.I * (p : ℂ)) xdot := by
  simp_rw [gidpLagrangian_def]
  have hsub : HasDerivAt (fun v : ℝ ↦ ((v - μ : ℝ) : ℂ)) 1 xdot := by
    simpa using ((hasDerivAt_id xdot).sub_const μ).ofReal_comp
  simpa using ((hsub.const_mul (Complex.I * (p : ℂ))).add_const (Kη (σ * p))).sub_const
    ((γ * (dμ - μ * (dσ / σ)) : ℝ) : ℂ)

/-- Derivative form of $\partial \mathcal{L}_\eta / \partial \dot{X} = i p$
(`Eq. STS path integral 8`). -/
theorem deriv_gidpLagrangian_xdot (Kη : ℝ → ℂ) (γ μ σ dμ dσ xdot p : ℝ) :
    deriv (fun v : ℝ ↦ gidpLagrangian Kη γ μ σ dμ dσ v p) xdot = Complex.I * (p : ℂ) :=
  (hasDerivAt_gidpLagrangian_xdot Kη γ μ σ dμ dσ xdot p).deriv

/-- Legendre-transform identity $\mathcal{H}_\eta = p_X \dot{X} - \mathcal{L}_\eta$
(`Eq. STS path integral 9`) for $p_X = i p$. -/
theorem gidpHamiltonian_eq_legendre (Kη : ℂ → ℂ) (γ μ σ dμ dσ xdot p : ℝ) :
    gidpHamiltonian Kη γ μ σ dμ dσ (Complex.I * (p : ℂ)) = Complex.I * (p : ℂ) * (xdot : ℂ) -
      gidpLagrangian (fun q : ℝ ↦ Kη (q : ℂ)) γ μ σ dμ dσ xdot p := by
  rw [gidpHamiltonian_def, gidpLagrangian_def,
    show -Complex.I * (σ : ℂ) * (Complex.I * (p : ℂ)) = ((σ * p : ℝ) : ℂ) by
      rw [show -Complex.I * (σ : ℂ) * (Complex.I * (p : ℂ)) =
        -(Complex.I * Complex.I) * ((σ : ℂ) * (p : ℂ)) by ring]; simp]
  push_cast; ring

/-- White-noise GIDP Hamiltonian reduces to the MSRJD Hamiltonian (`Eq. STS path integral 11`). -/
theorem msrjdHamiltonian_eq_gidpHamiltonian_whiteNoise (γ μ σ dμ dσ : ℝ) (pX : ℂ) :
    msrjdHamiltonian γ μ σ dμ dσ pX =
      gidpHamiltonian (fun z : ℂ ↦ -z ^ 2 / 2) γ μ σ dμ dσ pX := by
  rw [msrjdHamiltonian_def, gidpHamiltonian_def,
    show (-Complex.I * (σ : ℂ) * pX) ^ 2 = Complex.I ^ 2 * (σ : ℂ) ^ 2 * pX ^ 2 by ring,
    Complex.I_sq]; push_cast; ring

/-- Gaussian momentum integral in `Eq. STS path integral 10`. -/
theorem integral_exp_whiteNoise_momentum (μ σ xdot : ℝ) (hσ : σ ≠ 0) :
    (2 * (Real.pi : ℂ))⁻¹ * ∫ p : ℝ, Complex.exp
        (Complex.I * (p : ℂ) * ((xdot - μ : ℝ) : ℂ) - (σ : ℂ) ^ 2 * (p : ℂ) ^ 2 / 2) =
      (((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp (-((xdot - μ) ^ 2 / (2 * σ ^ 2))) : ℝ) : ℂ) := by
  rw [show (fun p : ℝ ↦ Complex.exp (Complex.I * (p : ℂ) * ((xdot - μ : ℝ) : ℂ) -
        (σ : ℂ) ^ 2 * (p : ℂ) ^ 2 / 2)) = fun p : ℝ ↦ Complex.exp
      (Complex.I * (p : ℂ) * ((xdot - μ : ℝ) : ℂ) - ((σ ^ 2 : ℝ) : ℂ) * (p : ℂ) ^ 2 / 2)
      from funext fun p ↦ by push_cast; rfl]
  exact complex_gaussian_fourier_integral (xdot - μ) (σ ^ 2) (sq_pos_of_ne_zero hσ)

/-- Full white-noise GIDP Lagrangian momentum integral (`Eq. STS path integral 10`). -/
theorem integral_exp_gidpLagrangian_whiteNoise (γ μ σ dμ dσ xdot : ℝ) (hσ : σ ≠ 0) :
    (2 * (Real.pi : ℂ))⁻¹ * ∫ p : ℝ, Complex.exp
        (gidpLagrangian (fun q : ℝ ↦ -((q : ℂ) ^ 2 / 2)) γ μ σ dμ dσ xdot p) =
      (((Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ *
        Real.exp (-((xdot - μ) ^ 2 / (2 * σ ^ 2)) - γ * (dμ - μ * (dσ / σ))) : ℝ) : ℂ) := by
  rw [show (fun p : ℝ ↦ Complex.exp (gidpLagrangian (fun q : ℝ ↦ -((q : ℂ) ^ 2 / 2))
        γ μ σ dμ dσ xdot p)) = fun p : ℝ ↦ Complex.exp
      (Complex.I * (p : ℂ) * ((xdot - μ : ℝ) : ℂ) - (σ : ℂ) ^ 2 * (p : ℂ) ^ 2 / 2) *
        Complex.exp (((-(γ * (dμ - μ * (dσ / σ))) : ℝ) : ℂ)) from funext fun p ↦ by
      rw [gidpLagrangian_def, ← Complex.exp_add]; congr 1; push_cast; ring,
    integral_mul_const, ← mul_assoc, integral_exp_whiteNoise_momentum μ σ xdot hσ,
    ← Complex.ofReal_exp, ← Complex.ofReal_mul, mul_assoc, ← Real.exp_add]
  congr 2

/-- Comparison with `omLagrangian` (`Eq. STS path integral 10`, `apssamp.tex:324`). -/
theorem omLagrangian_sign_discrepancy (γ μ σ dμ dσ xdot : ℝ) (hσ : σ ≠ 0) (hx : xdot ≠ μ) :
    -((xdot - μ) ^ 2 / (2 * σ ^ 2)) - γ * (dμ - μ * (dσ / σ)) ≠
      omLagrangian γ μ σ dμ dσ xdot := by
  rw [omLagrangian_def]
  have hpos : 0 < (xdot - μ) ^ 2 / (2 * σ ^ 2) :=
    div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx)) (by positivity)
  linarith

/-! ### Section 3.2 & Appendix B: Telescoping Phase, Convolution, and Propagator -/

/-- Exact finite-$N$ telescoping phase identity (`Eq. Drift-free 2`, `-p₁ X₀` at $n=0$). -/
theorem discrete_telescoping_phase {R : Type*} [CommRing R] (p X : ℕ → R) {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ Finset.range N, p (n + 1) * (X (n + 1) - X n) =
      p N * X N - p 1 * X 0 - ∑ n ∈ Finset.Ico 1 N, X n * (p (n + 1) - p n) := by
  induction N, hN using Nat.le_induction with
  | base => simp; ring
  | succ k hk ih => rw [Finset.sum_range_succ, ih, Finset.sum_Ico_succ_top hk]; ring

/-- **Note (`Eq. Drift-free 2`, `apssamp.tex:724`)**: Replacing the `-p₁ X₀` boundary term
in `discrete_telescoping_phase` by `-p₀ X₀` fails when `N = 1`, `p 0 = 0`, `p 1 = 1`, and
`X 0 = 1`. -/
theorem discrete_telescoping_phase_boundary_counterexample
    (p X : ℕ → ℝ) (N : ℕ) (hN : N = 1) (hp0 : p 0 = 0) (hp1 : p 1 = 1) (hX0 : X 0 = 1) :
    p N * X N - p 1 * X 0 ≠ p N * X N - p 0 * X 0 ∧
      ∑ n ∈ Finset.range N, p (n + 1) * (X (n + 1) - X n) ≠
        p N * X N - p 0 * X 0 - ∑ n ∈ Finset.Ico 1 N, X n * (p (n + 1) - p n) := by
  subst hN; simp [hp0, hp1, hX0]

/-- $N$-fold convolution of a finite measure with `charFun = exp (ε K)` has `charFun = exp (Nε K)`
(`Eq. STS path integral 12`, `Eq. Drift-free 3`). -/
theorem charFun_iterate_conv (μ : Measure ℝ) [IsFiniteMeasure μ] (K : ℝ → ℂ) (ε : ℝ) (N : ℕ)
    (hμ : ∀ p : ℝ, charFun μ p = Complex.exp ((ε : ℂ) * K p)) (p : ℝ) :
    charFun (μ.convolutionPower N) p = Complex.exp (((N : ℝ) * ε : ℂ) * K p) := by
  rw [MeasureTheory.Measure.charFun_convolutionPower, hμ, ← Complex.exp_nat_mul]
  congr 1; push_cast; ring

/-- Additive drift-free propagator (`Eq. STS path integral 12`, `Eq. Drift-free 3`). -/
def driftFreePropagator (K : ℝ → ℂ) (τ x₀ x_f : ℝ) : ℝ :=
  (2 * Real.pi)⁻¹ *
    (∫ p : ℝ, Complex.exp (-(p * (x_f - x₀) * Complex.I)) * Complex.exp ((τ : ℂ) * K p)).re

theorem driftFreePropagator_def (K : ℝ → ℂ) (τ x₀ x_f : ℝ) :
    driftFreePropagator K τ x₀ x_f = (2 * Real.pi)⁻¹ * (∫ p : ℝ,
      Complex.exp (-(p * (x_f - x₀) * Complex.I)) * Complex.exp ((τ : ℂ) * K p)).re := by
  rw [driftFreePropagator]

@[simp, grind =] theorem driftFreePropagator_apply (K : ℝ → ℂ) (τ x₀ x_f : ℝ) :
    driftFreePropagator K τ x₀ x_f = (2 * Real.pi)⁻¹ * (∫ p : ℝ,
      Complex.exp (-(p * (x_f - x₀) * Complex.I)) * Complex.exp ((τ : ℂ) * K p)).re := by
  rw [driftFreePropagator]

/-- Inversion density of `μ.convolutionPower N` equals `driftFreePropagator K τ x₀ x_f`
(`Eq. 12`, `Eq. Drift-free 3`). -/
theorem charFunDensity_iterate_conv_eq_driftFreePropagator (μ : Measure ℝ) [IsFiniteMeasure μ]
    (K : ℝ → ℂ) {τ : ℝ} {N : ℕ} (hN : N ≠ 0)
    (hμ : ∀ p : ℝ, charFun μ p = Complex.exp (((τ / N : ℝ) : ℂ) * K p)) (x₀ x_f : ℝ) :
    MeasureTheory.Measure.charFunDensity (μ.convolutionPower N) (x_f - x₀) =
      driftFreePropagator K τ x₀ x_f := by
  rw [MeasureTheory.Measure.charFunDensity_def, driftFreePropagator_def]
  congr 2; refine integral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only
  push_cast; rw [charFun_iterate_conv μ K (τ / N) N hμ p, ← Complex.ofReal_mul,
    mul_div_cancel₀ τ (Nat.cast_ne_zero.mpr hN)]

/-- Lebesgue density of `μ.convolutionPower N` equals `driftFreePropagator K τ 0` (`Eq. 12`,
`Eq. Drift-free 3`). -/
theorem eq_withDensity_iterate_conv (μ : Measure ℝ) [IsFiniteMeasure μ] (K : ℝ → ℂ)
    {τ : ℝ} {N : ℕ} (hN : N ≠ 0)
    (hμ : ∀ p : ℝ, charFun μ p = Complex.exp (((τ / N : ℝ) : ℂ) * K p))
    (hint : Integrable (fun p : ℝ ↦ Complex.exp ((τ : ℂ) * K p))) :
    μ.convolutionPower N =
      volume.withDensity (fun z ↦ ENNReal.ofReal (driftFreePropagator K τ 0 z)) := by
  have hint_cf : Integrable (charFun (μ.convolutionPower N)) := by
    rwa [show charFun (μ.convolutionPower N) = fun p ↦ Complex.exp ((τ : ℂ) * K p) from
      funext fun p ↦ by
        rw [charFun_iterate_conv μ K (τ / N) N hμ p]
        congr 2; exact_mod_cast mul_div_cancel₀ τ (Nat.cast_ne_zero.mpr hN)]
  rw [MeasureTheory.Measure.eq_withDensity_charFunDensity hint_cf]
  congr 1; ext z
  rw [← sub_zero z, charFunDensity_iterate_conv_eq_driftFreePropagator μ K hN hμ 0 z, sub_zero]

/-- Under $\tau \mathcal{K}_\eta(p; \lambda) = \mathcal{K}_\eta(p; S(\tau, \lambda))$, the
drift-free propagator equals the scaled noise density (`Eq. STS path integral 13`–`14`). -/
theorem driftFreePropagator_eq_scaled_density {Λ : Type*} (K : Λ → ℝ → ℂ) (S : ℝ → Λ → Λ)
    (l : Λ) (τ x₀ x_f : ℝ) (hscale : ∀ p : ℝ, (τ : ℂ) * K l p = K (S τ l) p)
    (μScaled : Measure ℝ) (hμ : ∀ p : ℝ, charFun μScaled p = Complex.exp (K (S τ l) p)) :
    driftFreePropagator (K l) τ x₀ x_f =
      MeasureTheory.Measure.charFunDensity μScaled (x_f - x₀) := by
  rw [driftFreePropagator_def, MeasureTheory.Measure.charFunDensity_def]
  congr 2; refine integral_congr_ae (ae_of_all _ fun p ↦ ?_); dsimp only
  rw [hscale p, hμ p]; push_cast; rfl

/-- Measure-level equality of `μStep.convolutionPower N` and `μScaled` (`Eq. 13`–`14`). -/
theorem iterate_conv_eq_scaled_measure {Λ : Type*} (K : Λ → ℝ → ℂ) (S : ℝ → Λ → Λ)
    (l : Λ) (τ : ℝ) {N : ℕ} (hN : N ≠ 0)
    (hscale : ∀ p : ℝ, (τ : ℂ) * K l p = K (S τ l) p)
    (μStep μScaled : Measure ℝ) [IsFiniteMeasure μStep] [IsFiniteMeasure μScaled]
    (hStep : ∀ p : ℝ, charFun μStep p = Complex.exp (((τ / N : ℝ) : ℂ) * K l p))
    (hScaled : ∀ p : ℝ, charFun μScaled p = Complex.exp (K (S τ l) p)) :
    μStep.convolutionPower N = μScaled := by
  refine Measure.ext_of_charFun ?_; ext p
  rw [charFun_iterate_conv μStep (K l) (τ / N) N hStep p, ← Complex.ofReal_mul,
    mul_div_cancel₀ τ (Nat.cast_ne_zero.mpr hN), hscale p, hScaled p]

end Papers.arxiv_2410_01387
