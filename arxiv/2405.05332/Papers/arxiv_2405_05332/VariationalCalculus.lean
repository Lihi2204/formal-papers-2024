module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikita A. Nemkov, Evgeniy O. Kiktenko,
   Aleksey K. Fedorov, "Barren plateaus are swamped with traps", arXiv:2405.05332,
   https://arxiv.org/abs/2405.05332, DOI: https://doi.org/10.1103/PhysRevA.111.012441. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Papers.arxiv_2405_05332.TrigPoly
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.Calculus.Taylor.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Variational calculus, parameter-shift rules, and Hessian spectral bounds

This module develops the differential calculus and linear-algebraic optimality machinery for
`arXiv:2405.05332` ("Barren plateaus are swamped with traps"):

- **Partial derivatives and Hessian matrix** (`partialDeriv`, `hessianMatrix`) on parameter
  vectors `φ : ι → ℝ`.
- **Parameter-shift rules** (`partialDeriv_eq_paramShift`, Eq. (6) `\label{shift}`;
  `hessianMatrix_eq_paramShift`), symmetry of the Hessian, vanishing uniform expectations of
  gradient and Hessian entries, and exact variance contraction (`variance_partialDeriv_le`,
  `variance_hessianEntry_le`).
- **Necessary optimality conditions**: at any local minimum of a coordinatewise degree-1
  trigonometric polynomial, all partial derivatives vanish and the Hessian is positive
  semidefinite (`IsTrigPolyDegOne.partialDeriv_eq_zero_of_isLocalMin`,
  `IsTrigPolyDegOne.hessianMatrix_posSemidef_of_isLocalMin`).
- **Spectral perturbation and Frobenius bounds**: adding a positive semidefinite matrix cannot
  lower the minimum eigenvalue (`eigenvalues_add_ge_of_posSemidef`), and every eigenvalue of a
  real symmetric matrix satisfies `λ² ≤ ∑ k l, (H k l)²`
  (`IsHermitian.eigenvalues_sq_le_frobenius_sq`).
- **Third-order Taylor bound** (`taylor_quad_remainder_bound`), supporting the exact local
  minimum criterion of Section 3.5 (Eq. (13)).
-/

public section

namespace Papers.arxiv_2405_05332

open MeasureTheory ProbabilityTheory Finset Matrix
open scoped Real ENNReal

/-! ### Partial derivatives, Hessian, and the parameter-shift rule -/

/-- The `k`-th partial derivative of `F : (ι → ℝ) → ℝ` at `φ`. -/
noncomputable def partialDeriv {ι : Type*} [DecidableEq ι] (k : ι) (F : (ι → ℝ) → ℝ)
    (φ : ι → ℝ) : ℝ :=
  deriv (fun t : ℝ ↦ F (Function.update φ k t)) (φ k)

/-- The Hessian matrix `∇² F(φ)` with entries `∂_k ∂_l F(φ)`. -/
noncomputable def hessianMatrix {ι : Type*} [DecidableEq ι] (F : (ι → ℝ) → ℝ)
    (φ : ι → ℝ) : Matrix ι ι ℝ :=
  fun k l ↦ partialDeriv k (partialDeriv l F) φ

/-- Entry evaluation of `hessianMatrix`. -/
theorem hessianMatrix_apply {ι : Type*} [DecidableEq ι] (F : (ι → ℝ) → ℝ)
    (φ : ι → ℝ) (k l : ι) :
    hessianMatrix F φ k l = partialDeriv k (partialDeriv l F) φ := by
  rfl

/-- Single-variable parameter-shift rule for degree-1 trigonometric polynomials. -/
theorem deriv_eq_paramShift_1D {f : ℝ → ℝ} (hf : IsTrigPolyDegOne1D f) (x : ℝ) :
    deriv f x = (1 / 2 : ℝ) * (f (x + Real.pi / 2) - f (x - Real.pi / 2)) := by
  rcases (isTrigPolyDegOne1D_iff f).mp hf with ⟨a, b, c, h⟩
  have heq : f = fun t ↦ a + b * Real.cos t + c * Real.sin t := funext h
  have hd : HasDerivAt f (-b * Real.sin x + c * Real.cos x) x := by
    rw [heq]
    have h1 : HasDerivAt (fun t : ℝ ↦ a + b * Real.cos t) (0 + b * (-Real.sin x)) x :=
      (hasDerivAt_const x a).add ((Real.hasDerivAt_cos x).const_mul b)
    have h2 : HasDerivAt (fun t : ℝ ↦ c * Real.sin t) (c * Real.cos x) x :=
      (Real.hasDerivAt_sin x).const_mul c
    convert h1.add h2 using 1
    ring
  rw [hd.deriv, h (x + Real.pi / 2), h (x - Real.pi / 2),
    Real.cos_add_pi_div_two, Real.sin_add_pi_div_two,
    Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
  ring

/-- **Parameter-shift rule for partial derivatives (Eq. (6)):**
for any coordinatewise degree-1 trigonometric polynomial `F`,
`∂_k F(φ) = (1/2) F(φ + (π/2) e_k) - (1/2) F(φ - (π/2) e_k)`. -/
theorem partialDeriv_eq_paramShift {ι : Type*} [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegOne F) (k : ι) (φ : ι → ℝ) :
    partialDeriv k F φ =
      (1 / 2 : ℝ) * (F (φ + Pi.single k (Real.pi / 2)) - F (φ - Pi.single k (Real.pi / 2))) := by
  rw [partialDeriv, deriv_eq_paramShift_1D (hF.slice φ k)]
  have h1 : Function.update φ k (φ k + Real.pi / 2) = φ + Pi.single k (Real.pi / 2) := by
    ext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  have h2 : Function.update φ k (φ k - Real.pi / 2) = φ - Pi.single k (Real.pi / 2) := by
    ext j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  rw [h1, h2]

/-- Partial derivatives of a coordinatewise degree-1 trigonometric polynomial are again
coordinatewise degree-1 trigonometric polynomials. -/
theorem IsTrigPolyDegOne.isTrigPolyDegOne_partialDeriv {ι : Type*} [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegOne F) (k : ι) :
    IsTrigPolyDegOne (partialDeriv k F) := by
  have heq : partialDeriv k F = fun φ ↦
      (1 / 2 : ℝ) * (F (φ + Pi.single k (Real.pi / 2)) -
        F (φ + (-Pi.single k (Real.pi / 2)))) := by
    ext φ
    rw [partialDeriv_eq_paramShift hF k φ]
    have hsub : φ - Pi.single k (Real.pi / 2) = φ + -Pi.single k (Real.pi / 2) := sub_eq_add_neg _ _
    rw [hsub]
  rw [heq]
  exact ((hF.shift _).sub (hF.shift _)).const_mul (1 / 2)

/-- **Four-point parameter-shift rule for Hessian entries** of a coordinatewise degree-1
trigonometric polynomial (holds uniformly for both `k ≠ l` and `k = l`). -/
theorem hessianMatrix_eq_paramShift {ι : Type*} [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegOne F) (φ : ι → ℝ) (k l : ι) :
    hessianMatrix F φ k l =
      (1 / 4 : ℝ) *
        (F (φ + Pi.single k (Real.pi / 2) + Pi.single l (Real.pi / 2))
         - F (φ + Pi.single k (Real.pi / 2) - Pi.single l (Real.pi / 2))
         - F (φ - Pi.single k (Real.pi / 2) + Pi.single l (Real.pi / 2))
         + F (φ - Pi.single k (Real.pi / 2) - Pi.single l (Real.pi / 2))) := by
  rw [hessianMatrix_apply, partialDeriv_eq_paramShift (hF.isTrigPolyDegOne_partialDeriv l) k,
    partialDeriv_eq_paramShift hF l, partialDeriv_eq_paramShift hF l]
  ring

/-- Hessian entries of a coordinatewise degree-1 trigonometric polynomial are coordinatewise
degree-1 trigonometric polynomials. -/
theorem IsTrigPolyDegOne.isTrigPolyDegOne_hessianEntry {ι : Type*} [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegOne F) (k l : ι) :
    IsTrigPolyDegOne (fun φ ↦ hessianMatrix F φ k l) :=
  (hF.isTrigPolyDegOne_partialDeriv l).isTrigPolyDegOne_partialDeriv k

/-- The Hessian matrix of a coordinatewise degree-1 trigonometric polynomial is symmetric
(Hermitian over `ℝ`). -/
theorem IsTrigPolyDegOne.hessianMatrix_isHermitian {ι : Type*} [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegOne F) (φ : ι → ℝ) :
    (hessianMatrix F φ).IsHermitian := by
  ext k l
  simp only [conjTranspose_apply, star_trivial, hessianMatrix_eq_paramShift hF]
  have h1 : φ + Pi.single l (Real.pi / 2) + Pi.single k (Real.pi / 2) =
      φ + Pi.single k (Real.pi / 2) + Pi.single l (Real.pi / 2) := by abel
  have h2 : φ + Pi.single l (Real.pi / 2) - Pi.single k (Real.pi / 2) =
      φ - Pi.single k (Real.pi / 2) + Pi.single l (Real.pi / 2) := by abel
  have h3 : φ - Pi.single l (Real.pi / 2) + Pi.single k (Real.pi / 2) =
      φ + Pi.single k (Real.pi / 2) - Pi.single l (Real.pi / 2) := by abel
  have h4 : φ - Pi.single l (Real.pi / 2) - Pi.single k (Real.pi / 2) =
      φ - Pi.single k (Real.pi / 2) - Pi.single l (Real.pi / 2) := by abel
  rw [h1, h2, h3, h4]
  ring

/-- Linearity of `partialDeriv` under addition for coordinatewise degree-1 trigonometric
polynomials. -/
theorem partialDeriv_add {ι : Type*} [DecidableEq ι]
    {F G : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegOne F) (hG : IsTrigPolyDegOne G)
    (k : ι) (φ : ι → ℝ) :
    partialDeriv k (fun ψ ↦ F ψ + G ψ) φ = partialDeriv k F φ + partialDeriv k G φ := by
  rw [partialDeriv_eq_paramShift (hF.add hG), partialDeriv_eq_paramShift hF,
    partialDeriv_eq_paramShift hG]
  ring

/-- Linearity of `hessianMatrix` under addition for coordinatewise degree-1 trigonometric
polynomials. -/
theorem hessianMatrix_add {ι : Type*} [DecidableEq ι]
    {F G : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegOne F) (hG : IsTrigPolyDegOne G)
    (φ : ι → ℝ) :
    hessianMatrix (fun ψ ↦ F ψ + G ψ) φ = hessianMatrix F φ + hessianMatrix G φ := by
  ext k l
  rw [Matrix.add_apply, hessianMatrix_eq_paramShift (hF.add hG),
    hessianMatrix_eq_paramShift hF, hessianMatrix_eq_paramShift hG]
  ring

/-- Every partial derivative of a coordinatewise degree-1 trigonometric polynomial has zero
uniform expectation. -/
theorem integral_partialDeriv_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegOne F) (k : ι) :
    ∫ φ, partialDeriv k F φ ∂uniformAnglePiMeasure ι = 0 := by
  have heq : partialDeriv k F = fun φ ↦
      (1 / 2 : ℝ) * (F (φ + Pi.single k (Real.pi / 2)) -
        F (φ + (-Pi.single k (Real.pi / 2)))) := by
    ext φ
    rw [partialDeriv_eq_paramShift hF k φ]
    have hsub : φ - Pi.single k (Real.pi / 2) = φ + -Pi.single k (Real.pi / 2) := sub_eq_add_neg _ _
    rw [hsub]
  rw [heq, integral_const_mul,
    integral_sub ((hF.shift _).toDegTwo.integrable _) ((hF.shift _).toDegTwo.integrable _),
    integral_uniformAnglePiMeasure_shift hF.toDegTwo,
    integral_uniformAnglePiMeasure_shift hF.toDegTwo, sub_self, mul_zero]

/-- Every Hessian entry of a coordinatewise degree-1 trigonometric polynomial has zero uniform
expectation. -/
theorem integral_hessianEntry_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegOne F) (k l : ι) :
    ∫ φ, hessianMatrix F φ k l ∂uniformAnglePiMeasure ι = 0 :=
  integral_partialDeriv_eq_zero (hF.isTrigPolyDegOne_partialDeriv l) k

/-- Variance of any partial derivative is bounded above by the variance of `F`. -/
theorem variance_partialDeriv_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegOne F) (k : ι) :
    variance (partialDeriv k F) (uniformAnglePiMeasure ι) ≤
      variance F (uniformAnglePiMeasure ι) := by
  set μ := uniformAnglePiMeasure ι
  set m := ∫ ψ, F ψ ∂μ
  have hFm : IsTrigPolyDegOne (fun ψ ↦ F ψ - m) := hF.sub (isTrigPolyDegOne_const m)
  rw [variance_of_integral_eq_zero
      (hF.isTrigPolyDegOne_partialDeriv k).toDegTwo.continuous.measurable.aemeasurable
      (integral_partialDeriv_eq_zero hF k),
    variance_eq_integral hF.toDegTwo.continuous.measurable.aemeasurable]
  have hpt : ∀ φ, partialDeriv k F φ ^ 2 ≤
      (1 / 2 : ℝ) * (F (φ + Pi.single k (Real.pi / 2)) - m) ^ 2 +
        (1 / 2 : ℝ) * (F (φ + (-Pi.single k (Real.pi / 2))) - m) ^ 2 := by
    intro φ
    rw [partialDeriv_eq_paramShift hF k φ]
    have hsub : φ - Pi.single k (Real.pi / 2) = φ + -Pi.single k (Real.pi / 2) := sub_eq_add_neg _ _
    rw [hsub]
    nlinarith [sq_nonneg ((F (φ + Pi.single k (Real.pi / 2)) - m) +
      (F (φ + -Pi.single k (Real.pi / 2)) - m))]
  have h1 : Integrable (fun φ ↦ (1 / 2 : ℝ) * (F (φ + Pi.single k (Real.pi / 2)) - m) ^ 2) μ :=
    ((hFm.shift _).sq.const_mul _).integrable μ
  have h2 : Integrable (fun φ ↦ (1 / 2 : ℝ) * (F (φ + -Pi.single k (Real.pi / 2)) - m) ^ 2) μ :=
    ((hFm.shift _).sq.const_mul _).integrable μ
  calc
    ∫ φ, partialDeriv k F φ ^ 2 ∂μ ≤
        ∫ φ, ((1 / 2 : ℝ) * (F (φ + Pi.single k (Real.pi / 2)) - m) ^ 2 +
          (1 / 2 : ℝ) * (F (φ + -Pi.single k (Real.pi / 2)) - m) ^ 2) ∂μ :=
      integral_mono ((hF.isTrigPolyDegOne_partialDeriv k).sq.integrable μ) (h1.add h2) hpt
    _ = (1 / 2 : ℝ) * ∫ φ, (F (φ + Pi.single k (Real.pi / 2)) - m) ^ 2 ∂μ +
        (1 / 2 : ℝ) * ∫ φ, (F (φ + -Pi.single k (Real.pi / 2)) - m) ^ 2 ∂μ := by
      rw [integral_add h1 h2, integral_const_mul, integral_const_mul]
    _ = ∫ φ, (F φ - m) ^ 2 ∂μ := by
      rw [integral_uniformAnglePiMeasure_shift hFm.sq,
        integral_uniformAnglePiMeasure_shift hFm.sq]
      ring

/-- Variance of any Hessian entry is bounded above by the variance of `F`. -/
theorem variance_hessianEntry_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegOne F) (k l : ι) :
    variance (fun φ ↦ hessianMatrix F φ k l) (uniformAnglePiMeasure ι) ≤
      variance F (uniformAnglePiMeasure ι) :=
  (variance_partialDeriv_le (hF.isTrigPolyDegOne_partialDeriv l) k).trans
    (variance_partialDeriv_le hF l)

/-! ### Local minimum calculus and spectral bounds -/

/-- Directional derivative along a line `s ↦ φ + s • v` equals the inner product with partial
derivatives. -/
theorem hasDerivAt_comp_line {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ (⊤ : ℕ∞) F) (φ v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ F (φ + s • v)) (∑ k : ι, v k * partialDeriv k F (φ + t • v)) t := by
  have hdiff : DifferentiableAt ℝ F (φ + t • v) :=
    (hF.differentiable (by simp)).differentiableAt
  have hline : HasDerivAt (fun s : ℝ ↦ φ + s • v) v t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s • v) ((1 : ℝ) • v) t := (hasDerivAt_id t).smul_const v
    have h2 := (hasDerivAt_const t φ).add h1
    simpa [Pi.add_def] using h2
  have hcomp : HasDerivAt (fun s : ℝ ↦ F (φ + s • v)) (fderiv ℝ F (φ + t • v) v) t :=
    hdiff.hasFDerivAt.comp_hasDerivAt t hline
  have hv_sum : v = ∑ k : ι, v k • Pi.single (M := fun _ : ι ↦ ℝ) k (1 : ℝ) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hpd : ∀ k : ι,
      fderiv ℝ F (φ + t • v) (Pi.single (M := fun _ : ι ↦ ℝ) k (1 : ℝ)) =
        partialDeriv k F (φ + t • v) := by
    intro k
    have hupd : (fun s : ℝ ↦ Function.update (φ + t • v) k s) =
        fun s : ℝ ↦ (φ + t • v) +
          (s - (φ + t • v) k) • Pi.single (M := fun _ : ι ↦ ℝ) k (1 : ℝ) := by
      ext s j
      by_cases hj : j = k
      · subst hj; simp
      · simp [hj]
    have hline_k : HasDerivAt (fun s : ℝ ↦ Function.update (φ + t • v) k s)
        (Pi.single (M := fun _ : ι ↦ ℝ) k (1 : ℝ)) ((φ + t • v) k) := by
      rw [hupd]
      have h1 : HasDerivAt (fun s : ℝ ↦ s - (φ + t • v) k) (1 - 0) ((φ + t • v) k) :=
        (hasDerivAt_id ((φ + t • v) k)).sub (hasDerivAt_const _ _)
      have h2 := (hasDerivAt_const ((φ + t • v) k) (φ + t • v)).add
        (h1.smul_const (Pi.single (M := fun _ : ι ↦ ℝ) k (1 : ℝ)))
      simpa [Pi.add_def] using h2
    have hdiff' : DifferentiableAt ℝ F (Function.update (φ + t • v) k ((φ + t • v) k)) := by
      simpa only [Function.update_eq_self] using hdiff
    have hc := hdiff'.hasFDerivAt.comp_hasDerivAt ((φ + t • v) k) hline_k
    have hder := hc.deriv
    simpa only [partialDeriv, Function.comp_def, Function.update_eq_self] using hder.symm
  have hsum_eq : fderiv ℝ F (φ + t • v) v = ∑ k : ι, v k * partialDeriv k F (φ + t • v) := by
    conv_lhs =>
      arg 2
      rw [hv_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, hpd k]
  rwa [hsum_eq] at hcomp

/-- Second directional derivative along a line `s ↦ φ + s • v` equals the Hessian quadratic form. -/
theorem hasDerivAt_second_comp_line {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegOne F) (φ v : ι → ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ deriv (fun u : ℝ ↦ F (φ + u • v)) s)
      (v ⬝ᵥ (hessianMatrix F (φ + t • v) *ᵥ v)) t := by
  have hfirst : (fun s : ℝ ↦ deriv (fun u : ℝ ↦ F (φ + u • v)) s) =
      fun s : ℝ ↦ ∑ k : ι, v k * partialDeriv k F (φ + s • v) := by
    ext s
    exact (hasDerivAt_comp_line hF.toDegTwo.contDiff φ v s).deriv
  rw [hfirst]
  have hsum :
      HasDerivAt (fun s : ℝ ↦ ∑ k : ι, v k * partialDeriv k F (φ + s • v))
        (∑ k : ι, v k * ∑ l : ι, v l * partialDeriv l (partialDeriv k F) (φ + t • v)) t := by
    refine HasDerivAt.fun_sum fun k _ ↦ ?_
    exact (hasDerivAt_comp_line (hF.isTrigPolyDegOne_partialDeriv k).toDegTwo.contDiff φ v t
      |>.const_mul (v k))
  convert hsum using 1
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  have hsymm := congrFun (congrFun (hF.hessianMatrix_isHermitian (φ + t • v)).eq l) k
  simp only [conjTranspose_apply, star_trivial, hessianMatrix_apply] at hsymm
  rw [hessianMatrix_apply, ← hsymm]
  ring

private theorem second_deriv_nonneg_of_isLocalMin_1D {g : ℝ → ℝ}
    (hg1 : Differentiable ℝ g) (hg2 : Differentiable ℝ (deriv g))
    (hmin : IsLocalMin g 0) : 0 ≤ deriv (deriv g) 0 := by
  by_contra hlt
  push Not at hlt
  have h0 : deriv g 0 = 0 := hmin.deriv_eq_zero
  have hd : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 := hg2.differentiableAt.hasDerivAt
  have hslope : Filter.Tendsto (fun t : ℝ ↦ (deriv g t - deriv g 0) / (t - 0))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (deriv (deriv g) 0)) := by
    have hsub : Set.Ioi (0 : ℝ) ⊆ {(0 : ℝ)}ᶜ := fun x hx ↦ ne_of_gt hx
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left (nhdsWithin_mono 0 hsub)
    have hfun : slope (deriv g) 0 = fun t : ℝ ↦ (deriv g t - deriv g 0) / (t - 0) := by
      ext t
      rw [slope_def_field]
    rwa [hfun] at h1
  have hneg_ev : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), (deriv g t - deriv g 0) / (t - 0) < 0 :=
    hslope.eventually (Iio_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff] at hneg_ev
  rcases Metric.eventually_nhds_iff.mp (hneg_ev.and hmin) with ⟨δ, hδ, hboth⟩
  have hhalf_pos : 0 < δ / 2 := half_pos hδ
  have hhalf_dist : dist (δ / 2) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hhalf_pos]
    linarith
  have hle_min : g 0 ≤ g (δ / 2) := (hboth hhalf_dist).2
  have hmv : ∃ c ∈ Set.Ioo 0 (δ / 2), deriv g c = (g (δ / 2) - g 0) / (δ / 2 - 0) :=
    exists_deriv_eq_slope g hhalf_pos hg1.continuous.continuousOn
      (fun x _ ↦ hg1.differentiableAt.differentiableWithinAt)
  rcases hmv with ⟨c, ⟨hc0, hcd⟩, hce⟩
  have hc_dist : dist c 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hc0]
    linarith
  have hneg_c : (deriv g c - deriv g 0) / (c - 0) < 0 := (hboth hc_dist).1 hc0
  rw [h0, sub_zero, sub_zero, div_neg_iff] at hneg_c
  have hdc_neg : deriv g c < 0 := by
    rcases hneg_c with ⟨_, h2⟩ | ⟨h1, _⟩
    · linarith
    · exact h1
  have hslope_nonneg : 0 ≤ (g (δ / 2) - g 0) / (δ / 2 - 0) :=
    div_nonneg (sub_nonneg.mpr hle_min) (by linarith)
  linarith

/-- At any local minimum `φ` of `F : (ι → ℝ) → ℝ`, all partial derivatives vanish. -/
theorem partialDeriv_eq_zero_of_isLocalMin {ι : Type*} [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} {φ : ι → ℝ}
    (hmin : IsLocalMin F φ) (k : ι) : partialDeriv k F φ = 0 := by
  have h1D : IsLocalMin (fun t : ℝ ↦ F (Function.update φ k t)) (φ k) := by
    have hcont : ContinuousAt (fun t : ℝ ↦ Function.update φ k t) (φ k) := by
      refine continuousAt_pi.mpr fun j ↦ ?_
      by_cases hj : j = k
      · subst hj
        have hfun : (fun t : ℝ ↦ Function.update φ j t j) = id := funext fun t ↦ by simp
        rw [hfun]
        exact continuousAt_id
      · simpa [hj] using continuousAt_const
    have htend : Filter.Tendsto (fun t : ℝ ↦ Function.update φ k t) (nhds (φ k)) (nhds φ) := by
      simpa [Function.update_eq_self] using hcont.tendsto
    have hev : ∀ᶠ t in nhds (φ k), F φ ≤ F (Function.update φ k t) := htend.eventually hmin
    simpa only [IsLocalMin, IsMinFilter, Function.update_eq_self] using hev
  exact h1D.deriv_eq_zero

/-- At any local minimum `φ` of a coordinatewise degree-1 trigonometric polynomial `F`, the
Hessian matrix `hessianMatrix F φ` is positive semidefinite. -/
theorem IsTrigPolyDegOne.hessianMatrix_posSemidef_of_isLocalMin {ι : Type*} [Finite ι]
    [DecidableEq ι] {F : (ι → ℝ) → ℝ} (hF : IsTrigPolyDegOne F) {φ : ι → ℝ}
    (hmin : IsLocalMin F φ) : (hessianMatrix F φ).PosSemidef := by
  let _ := Fintype.ofFinite ι
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hF.hessianMatrix_isHermitian φ, fun v ↦ ?_⟩
  let g : ℝ → ℝ := fun s ↦ F (φ + s • v)
  have hg1 : Differentiable ℝ g := fun t ↦
    (hasDerivAt_comp_line hF.toDegTwo.contDiff φ v t).differentiableAt
  have hg2 : Differentiable ℝ (deriv g) := fun t ↦
    (hasDerivAt_second_comp_line hF φ v t).differentiableAt
  have hmin_g : IsLocalMin g 0 := by
    have hcont : ContinuousAt (fun s : ℝ ↦ φ + s • v) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have htend : Filter.Tendsto (fun s : ℝ ↦ φ + s • v) (nhds 0) (nhds φ) := by
      simpa using hcont.tendsto
    have hev : ∀ᶠ s in nhds (0 : ℝ), F φ ≤ F (φ + s • v) := htend.eventually hmin
    simpa only [IsLocalMin, IsMinFilter, g, zero_smul, add_zero] using hev
  have hnn := second_deriv_nonneg_of_isLocalMin_1D hg1 hg2 hmin_g
  have hval : deriv (deriv g) 0 = v ⬝ᵥ (hessianMatrix F φ *ᵥ v) := by
    simpa [g] using (hasDerivAt_second_comp_line hF φ v 0).deriv
  simpa [star_trivial, hval] using hnn

/-- For any real symmetric matrix `H`, every eigenvalue `λ` satisfies `λ² ≤ ∑ k l, (H k l)²`. -/
theorem IsHermitian.eigenvalues_sq_le_frobenius_sq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : Matrix ι ι ℝ} (hH : H.IsHermitian) (i : ι) :
    hH.eigenvalues i ^ 2 ≤ ∑ k : ι, ∑ l : ι, H k l ^ 2 := by
  let v : ι → ℝ := ⇑(hH.eigenvectorBasis i)
  have hnorm : ∑ k : ι, v k ^ 2 = 1 := by
    have h1 : ‖hH.eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [hH.eigenvectorBasis.orthonormal.1 i, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [v, Real.norm_eq_abs, sq_abs] using h1
  have heig : hH.eigenvalues i = ∑ k : ι, ∑ l : ι, v k * H k l * v l := by
    rw [hH.eigenvalues_eq i]
    simp only [RCLike.re_to_real, dotProduct, star_trivial, Matrix.mulVec, Finset.mul_sum, v]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [heig]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (ι × ι))
    (fun p ↦ H p.1 p.2) (fun p ↦ v p.1 * v p.2)
  have hlhs : (∑ p : ι × ι, H p.1 p.2 * (v p.1 * v p.2)) =
      ∑ k : ι, ∑ l : ι, v k * H k l * v l := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  have hrhs1 : (∑ p : ι × ι, H p.1 p.2 ^ 2) = ∑ k : ι, ∑ l : ι, H k l ^ 2 :=
    Fintype.sum_prod_type _
  have hrhs2 : (∑ p : ι × ι, (v p.1 * v p.2) ^ 2) = 1 := by
    rw [Fintype.sum_prod_type]
    calc
      ∑ k : ι, ∑ l : ι, (v k * v l) ^ 2 = ∑ k : ι, v k ^ 2 * ∑ l : ι, v l ^ 2 := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = (∑ k : ι, v k ^ 2) * (∑ l : ι, v l ^ 2) := (Finset.sum_mul _ _ _).symm
      _ = 1 := by rw [hnorm, mul_one]
  rw [hlhs, hrhs1, hrhs2, mul_one] at hcs
  exact hcs

/-- Adding a positive semidefinite matrix `A` cannot lower the minimum eigenvalue of a symmetric
matrix `B`. -/
theorem eigenvalues_add_ge_of_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A B : Matrix ι ι ℝ} (hA : A.PosSemidef) (hB : B.IsHermitian) {μ : ℝ}
    (hμ : ∀ i : ι, μ ≤ hB.eigenvalues i) (i : ι) :
    μ ≤ (hA.isHermitian.add hB).eigenvalues i := by
  have hB_shift : (B - μ • (1 : Matrix ι ι ℝ)).PosSemidef := by
    have hHerm : (B - μ • (1 : Matrix ι ι ℝ)).IsHermitian := by
      refine hB.sub ?_
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_one]
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hHerm, fun v ↦ ?_⟩
    have hB_quad : μ * (v ⬝ᵥ v) ≤ v ⬝ᵥ (B *ᵥ v) := by
      let U : Matrix ι ι ℝ := hB.eigenvectorUnitary.1
      let w : ι → ℝ := Uᴴ *ᵥ v
      have hspec : B = U * Matrix.diagonal hB.eigenvalues * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, RCLike.ofReal_real_eq_id,
          star_eq_conjTranspose] using hB.spectral_theorem
      have hU : U * Uᴴ = 1 := by
        simpa [U, star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff.mp hB.eigenvectorUnitary.2
      have hvU : v ᵥ* U = w := by
        simp only [w, Matrix.conjTranspose_eq_transpose_of_trivial]
        simpa [Matrix.transpose_transpose] using (Matrix.vecMul_transpose Uᵀ v)
      have hvv : v ⬝ᵥ v = w ⬝ᵥ w := by
        calc
          v ⬝ᵥ v = v ⬝ᵥ ((U * Uᴴ) *ᵥ v) := by rw [hU, Matrix.one_mulVec]
          _ = v ⬝ᵥ (U *ᵥ w) := by simp only [w, Matrix.mulVec_mulVec]
          _ = (v ᵥ* U) ⬝ᵥ w := Matrix.dotProduct_mulVec v U w
          _ = w ⬝ᵥ w := by rw [hvU]
      have hBv : v ⬝ᵥ (B *ᵥ v) = ∑ j : ι, hB.eigenvalues j * w j ^ 2 := by
        have hstep1 : v ⬝ᵥ (B *ᵥ v) = v ⬝ᵥ ((U * Matrix.diagonal hB.eigenvalues * Uᴴ) *ᵥ v) := by
          conv_lhs => rw [hspec]
        calc
          v ⬝ᵥ (B *ᵥ v) = v ⬝ᵥ ((U * Matrix.diagonal hB.eigenvalues * Uᴴ) *ᵥ v) := hstep1
          _ = v ⬝ᵥ (U *ᵥ (Matrix.diagonal hB.eigenvalues *ᵥ w)) := by
            simp only [w, Matrix.mulVec_mulVec, Matrix.mul_assoc]
          _ = (v ᵥ* U) ⬝ᵥ (Matrix.diagonal hB.eigenvalues *ᵥ w) :=
            Matrix.dotProduct_mulVec v U _
          _ = w ⬝ᵥ (Matrix.diagonal hB.eigenvalues *ᵥ w) := by rw [hvU]
          _ = ∑ j : ι, hB.eigenvalues j * w j ^ 2 := by
            simp only [dotProduct, Matrix.mulVec_diagonal]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hvv, hBv]
      simp only [dotProduct, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have := hμ j
      nlinarith [sq_nonneg (w j)]
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul]
    linarith
  have hsum_psd : (A + (B - μ • (1 : Matrix ι ι ℝ))).PosSemidef := hA.add hB_shift
  have heig_nonneg :=
    Matrix.posSemidef_iff_dotProduct_mulVec.mp hsum_psd |>.2
      ⇑((hA.isHermitian.add hB).eigenvectorBasis i)
  let v : ι → ℝ := ⇑((hA.isHermitian.add hB).eigenvectorBasis i)
  have hv_norm : v ⬝ᵥ v = 1 := by
    have h1 : ‖(hA.isHermitian.add hB).eigenvectorBasis i‖ ^ 2 = 1 := by
      rw [(hA.isHermitian.add hB).eigenvectorBasis.orthonormal.1 i, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at h1
    simpa [v, dotProduct, Real.norm_eq_abs, sq_abs, sq] using h1
  have hv_eig : v ⬝ᵥ ((A + B) *ᵥ v) = (hA.isHermitian.add hB).eigenvalues i := by
    have h := (hA.isHermitian.add hB).eigenvalues_eq i
    simpa [v, RCLike.re_to_real, star_trivial] using h.symm
  have hrew : (A + (B - μ • (1 : Matrix ι ι ℝ))) = (A + B) - μ • (1 : Matrix ι ι ℝ) := by abel
  rw [hrew] at heig_nonneg
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul] at heig_nonneg
  change 0 ≤ v ⬝ᵥ ((A + B) *ᵥ v) - μ * (v ⬝ᵥ v) at heig_nonneg
  rw [hv_eig, hv_norm, mul_one] at heig_nonneg
  linarith

/-! ### Third-order Taylor remainder bound (Section 3.5, Eq. (13)) -/

/-- Third-order remainder bound for a smooth function `g : ℝ → ℝ` on `[0, 1]`. -/
theorem taylor_quad_remainder_bound {g : ℝ → ℝ}
    (hg : ContDiff ℝ (⊤ : ℕ∞) g) {M : ℝ}
    (hM : ∀ t ∈ Set.Icc (0 : ℝ) 1, |deriv (deriv (deriv g)) t| ≤ M) :
    |g 1 - (g 0 + deriv g 0 + (1 / 2 : ℝ) * deriv (deriv g) 0)| ≤ M / 6 := by
  have hg3 : ContDiffOn ℝ ((2 : ℕ) + 1) g (Set.uIcc 0 1) :=
    (hg.of_le (by simp)).contDiffOn
  rcases taylor_mean_remainder_lagrange_iteratedDeriv (f := g) (x := (1 : ℝ)) (x₀ := 0) (n := 2)
      zero_ne_one hg3 with ⟨c, hc, hrem⟩
  have hc_icc : c ∈ Set.Icc (0 : ℝ) 1 := by
    rw [Set.uIoo_of_le zero_le_one] at hc
    exact ⟨le_of_lt hc.1, le_of_lt hc.2⟩
  have htay : taylorWithinEval g 2 (Set.uIcc (0 : ℝ) 1) 0 1 =
      g 0 + deriv g 0 + (1 / 2 : ℝ) * deriv (deriv g) 0 := by
    rw [TauCeti.taylorWithinEval_uIcc_eq_univ zero_ne_one (hg.of_le (by simp)).contDiffAt,
      TauCeti.taylorWithinEval_univ_two]
    ring
  have hiter3 : iteratedDeriv 3 g c = deriv (deriv (deriv g)) c := by
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_one]
  rw [htay, hiter3] at hrem
  rw [hrem]
  have hfact : ((2 + 1).factorial : ℝ) = 6 := by norm_num
  rw [sub_zero, one_pow, mul_one, hfact, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  exact div_le_div_of_nonneg_right (hM c hc_icc) (by norm_num)

end Papers.arxiv_2405_05332
