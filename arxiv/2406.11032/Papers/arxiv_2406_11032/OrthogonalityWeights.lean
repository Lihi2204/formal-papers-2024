module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alexander Dyachenko, Carlos M. da Fonseca, and Mikhail Tyaglov, "$a$-potent Schwarz matrices and
Bessel-like Jacobi polynomials", arXiv:2406.11032, https://arxiv.org/abs/2406.11032. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2406_11032/README.md. -/

public import PaperLib.Analysis.OrthogonalPolynomials.FormalMoment
public import Papers.arxiv_2406_11032.ExactHankelAndMatrix
public import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Point-Supported Orthogonality Functional and Shifted Hankel Minors

Formalization of the first half of Section 3.2 (`\label{subsection:orthogonality}`, lines
1025–1255) of Alexander Dyachenko, Carlos M. da Fonseca, and Mikhail Tyaglov, *$a$-potent Schwarz
matrices and Bessel-like Jacobi polynomials* (`arXiv:2406.11032`):

1. **Point-supported linear functional `\mathcal{L}_n^a`** (`\eqref{linear.functional}`,
   `\eqref{Cauchy.integral}`, `\eqref{moments.functional}`): `schwarzPolyFunctional` on `K[X]`,
   `schwarzDiffFunctional` on `ℂ → ℂ`, Leibniz `(n - 1)`-st derivative representations, Cauchy
   circle integral formula over `|z - a| = r` (including `r = 2 ‖a‖`), Cauchy–Stieltjes resolvent
   identity for `(z - x)⁻¹`, and moment matching `\mathcal{L}_n^a(x^m) = s_m`.
2. **Shifted Hankel minors `D'_m(R)`** (`Lemma \eqref{Hankel.determinants.222}`, `Theorem
   \ref{Thm.sec.3}` `\eqref{Hankel.determinants.2222}`): `shiftedSchwarzHankelMatrix`,
   `shiftedSchwarzHankelDet`, `shiftedAlphaHankelMatrix`,
   `D'_m(R) = det(shiftedAlphaHankelMatrix) + a m D_m(R)`,
   `det(shiftedAlphaHankelMatrix) = a (n - m) D_m(R)`, and `D'_m(R) = a n D_m(R)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_11032

noncomputable section

open Finset Matrix PaperLib Polynomial
open scoped Matrix Polynomial Nat Real Topology

/-! ### 1. Point-supported linear functional `\mathcal{L}_n^a` -/

section LinearFunctional

private lemma iterate_derivative_add {R : Type*} [CommRing R] (k : ℕ) (f g : R[X]) :
    derivative^[k] (f + g) = derivative^[k] f + derivative^[k] g := by
  induction k generalizing f g with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, derivative_add, ih]

private lemma iterate_derivative_C_mul {R : Type*} [CommRing R] (k : ℕ) (c : R) (f : R[X]) :
    derivative^[k] (C c * f) = C c * derivative^[k] f := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih => simp only [Function.iterate_succ_apply, derivative_C_mul, ih]

private lemma iterate_derivative_X_pow {R : Type*} [CommRing R] (m r : ℕ) :
    derivative^[r] (X ^ m : R[X]) =
      if r ≤ m then C (m.descFactorial r : R) * X ^ (m - r) else 0 := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Function.iterate_succ_apply, derivative_X_pow, Nat.add_sub_cancel,
        iterate_derivative_C_mul, ih m]
      split_ifs with h1 h2 h3
      · rw [← mul_assoc, ← C_mul, ← Nat.cast_mul, ← Nat.succ_descFactorial_succ,
          show m - r = m + 1 - (r + 1) by omega]
      · omega
      · omega
      · simp

private lemma sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (n : ℕ) (g : ℕ → M) :
    ∑ k ∈ Icc 1 n, g (k - 1) = ∑ j ∈ range n, g j := by
  refine (sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_).symm
  · intro j hj; rw [mem_range] at hj; rw [mem_Icc]; omega
  · intro _ _ _ _ h; omega
  · intro k hk; rw [mem_Icc] at hk; exact ⟨k - 1, mem_range.mpr (by omega), by omega⟩
  · intro j _; simp

/-- The `K`-linear functional `\mathcal{L}_n^a` on `K[X]` (`\eqref{linear.functional}`, line 1034):
`\mathcal{L}_n^a(f) = \sum_{k=1}^n f^{(k-1)}(a) \alpha_k / (k - 1)!`. -/
def schwarzPolyFunctional {K : Type*} [Field K] [CharZero K] (n : ℕ) (a : K) : K[X] →ₗ[K] K where
  toFun f :=
    ∑ k ∈ Icc 1 n, (derivative^[k - 1] f).eval a * alphaCoeff n a k / ((k - 1).factorial : K)
  map_add' f g := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by rw [iterate_derivative_add, eval_add, add_mul, add_div]
  map_smul' c f := by
    rw [RingHom.id_apply, smul_eq_mul, mul_sum]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_C_mul, iterate_derivative_C_mul, eval_mul, eval_C]; ring

/-- Definitional unfolding of `schwarzPolyFunctional`. -/
theorem schwarzPolyFunctional_def {K : Type*} [Field K] [CharZero K] (n : ℕ) (a : K) :
    schwarzPolyFunctional n a =
      (⟨⟨fun f : K[X] ↦ ∑ k ∈ Icc 1 n,
          (derivative^[k - 1] f).eval a * alphaCoeff n a k / ((k - 1).factorial : K),
        fun f g ↦ map_add (schwarzPolyFunctional n a) f g⟩,
        fun c f ↦ map_smul (schwarzPolyFunctional n a) c f⟩ : K[X] →ₗ[K] K) := by
  ext f; rfl

/-- Pointwise evaluation formula for `schwarzPolyFunctional`. -/
theorem schwarzPolyFunctional_apply {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (a : K) (f : K[X]) :
    schwarzPolyFunctional n a f =
      ∑ k ∈ Icc 1 n,
        (derivative^[k - 1] f).eval a * alphaCoeff n a k / ((k - 1).factorial : K) :=
  rfl

@[simp, grind =]
theorem schwarzPolyFunctional_zero_left {K : Type*} [Field K] [CharZero K] (a : K) (f : K[X]) :
    schwarzPolyFunctional 0 a f = 0 := by
  simp [schwarzPolyFunctional_apply]

@[simp, grind =]
theorem schwarzPolyFunctional_zero_middle {K : Type*} [Field K] [CharZero K] (n : ℕ) (f : K[X]) :
    schwarzPolyFunctional n (0 : K) f = 0 := by
  rw [schwarzPolyFunctional_apply]
  refine sum_eq_zero fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
  rw [alphaCoeff_eq_of_mem _ hk1 (mem_Icc.mp hk).2, zero_pow (Nat.ne_of_gt hk1)]
  simp

private lemma choose_mul_factorial_sub_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    ((n - 1).choose (k - 1)) * (k - 1).factorial * (n - k).factorial = (n - 1).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show k - 1 ≤ n - 1 by omega)
  rwa [show n - 1 - (k - 1) = n - k by omega] at h

/-- **Leibniz derivative representation on polynomials (`\eqref{linear.functional}`, line 1036)**:
for `1 ≤ n` and `f : K[X]`,
`\mathcal{L}_n^a(f) = ((n - 1)!)⁻¹ * (f * q)^{(n-1)}(a)`. -/
theorem schwarzPolyFunctional_eq_inv_factorial_mul_iterateDeriv {K : Type*} [Field K] [CharZero K]
    {n : ℕ} (hn : 1 ≤ n) (a : K) (f : K[X]) :
    schwarzPolyFunctional n a f =
      ((n - 1).factorial : K)⁻¹ * (derivative^[n - 1] (f * schwarzQBinomPoly n a)).eval a := by
  have hsum_eq :
      ∑ k ∈ Icc 1 n, (derivative^[k - 1] f).eval a * alphaCoeff n a k / ((k - 1).factorial : K) =
        ∑ j ∈ range n,
          (derivative^[j] f).eval a * alphaCoeff n a (j + 1) / (j.factorial : K) := by
    rw [← sum_Icc_one_eq_sum_range]
    exact sum_congr rfl fun k hk ↦ by rw [Nat.sub_add_cancel (mem_Icc.mp hk).1]
  rw [schwarzPolyFunctional_apply, hsum_eq, iterate_derivative_mul,
    eval_finsetSum, mul_sum, show (n - 1).succ = n by omega,
    ← Finset.sum_range_reflect
      (fun j ↦ (derivative^[j] f).eval a * alphaCoeff n a (j + 1) / (j.factorial : K)) n]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := mem_range.mp hj
  rw [nsmul_eq_mul, eval_mul, eval_natCast, eval_mul,
    alphaCoeff_eq_inv_factorial_mul_iterate_derivative_eval a
      (by omega : 1 ≤ n - 1 - j + 1) (by omega),
    show n - (n - 1 - j + 1) = j by omega]
  have hbin : (((n - 1).choose j : K) * (j.factorial : K) * ((n - 1 - j).factorial : K)) =
      ((n - 1).factorial : K) := by
    simpa [Nat.cast_mul, show n - (j + 1) = n - 1 - j by omega] using
      congrArg (Nat.cast : ℕ → K)
        (choose_mul_factorial_sub_eq (n := n) (k := j + 1) (by omega) (by omega))
  field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : ((n - 1).factorial : K) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : (j.factorial : K) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : ((n - 1 - j).factorial : K) ≠ 0)]
  linear_combination -((derivative^[n - 1 - j] f).eval a *
    (derivative^[j] (schwarzQBinomPoly n a)).eval a) * hbin

/-- The linear functional `\mathcal{L}_n^a(f)` acting on `(n - 1)`-times differentiable complex
functions `f : ℂ → ℂ` (`\eqref{linear.functional}`, line 1034):
`\mathcal{L}_n^a(f) = \sum_{k=1}^n f^{(k-1)}(a) \alpha_k / (k - 1)!`. -/
def schwarzDiffFunctional (n : ℕ) (a : ℂ) (f : ℂ → ℂ) : ℂ :=
  ∑ k ∈ Icc 1 n, iteratedDeriv (k - 1) f a * alphaCoeff n a k / ((k - 1).factorial : ℂ)

/-- Definitional unfolding of `schwarzDiffFunctional`. -/
theorem schwarzDiffFunctional_def (n : ℕ) (a : ℂ) (f : ℂ → ℂ) :
    schwarzDiffFunctional n a f =
      ∑ k ∈ Icc 1 n, iteratedDeriv (k - 1) f a * alphaCoeff n a k / ((k - 1).factorial : ℂ) :=
  rfl

private lemma hasDerivAt_poly_eval (p : ℂ[X]) (z : ℂ) :
    HasDerivAt (fun x : ℂ ↦ p.eval x) (p.derivative.eval z) z := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    have hfun :
        (fun x : ℂ ↦ (p + q).eval x) = (fun x : ℂ ↦ p.eval x) + fun x : ℂ ↦ q.eval x :=
      funext fun _ ↦ eval_add
    rw [hfun]
    exact (ihp.add ihq).congr_deriv (by simp [eval_add])
  | monomial k c =>
    simpa [eval_monomial, derivative_monomial] using
      ((hasDerivAt_pow k z).const_mul c).congr_deriv (by ring)

private lemma differentiable_poly_eval (p : ℂ[X]) :
    Differentiable ℂ (fun x : ℂ ↦ p.eval x) :=
  fun z ↦ (hasDerivAt_poly_eval p z).differentiableAt

/-- Iterated complex derivative of polynomial evaluation `x ↦ p.eval x`. -/
theorem iteratedDeriv_poly_eval (p : ℂ[X]) (m : ℕ) (z : ℂ) :
    iteratedDeriv m (fun x : ℂ ↦ p.eval x) z = (derivative^[m] p).eval z := by
  induction m generalizing p z with
  | zero => simp
  | succ m ih =>
    rw [iteratedDeriv_succ', Function.iterate_succ_apply,
      show deriv (fun x : ℂ ↦ p.eval x) = fun x : ℂ ↦ p.derivative.eval x from
        funext fun x ↦ (hasDerivAt_poly_eval p x).deriv, ih]

/-- Compatibility between `schwarzDiffFunctional` and `schwarzPolyFunctional` on polynomials. -/
theorem schwarzDiffFunctional_poly_eval (n : ℕ) (a : ℂ) (p : ℂ[X]) :
    schwarzDiffFunctional n a (fun z ↦ p.eval z) = schwarzPolyFunctional n a p := by
  rw [schwarzDiffFunctional_def, schwarzPolyFunctional_apply]
  exact sum_congr rfl fun k _ ↦ by rw [iteratedDeriv_poly_eval]

/-- **Analytic Leibniz derivative representation (`\eqref{linear.functional}`, line 1036)**:
for `1 ≤ n` and `f : ℂ → ℂ` analytic at `a`,
`\mathcal{L}_n^a(f) = ((n - 1)!)⁻¹ * (d^{n-1}/dz^{n-1})(f(z) q(z))|_{z=a}`. -/
theorem schwarzDiffFunctional_eq_inv_factorial_mul_iteratedDeriv {n : ℕ} (hn : 1 ≤ n)
    (a : ℂ) {f : ℂ → ℂ} (hf : AnalyticAt ℂ f a) :
    schwarzDiffFunctional n a f =
      ((n - 1).factorial : ℂ)⁻¹ *
        iteratedDeriv (n - 1) (fun z ↦ f z * (schwarzQBinomPoly n a).eval z) a := by
  let q : ℂ[X] := schwarzQBinomPoly n a
  have hq_cont : ContDiffAt ℂ (n - 1 : ℕ) (fun z : ℂ ↦ q.eval z) a :=
    ((differentiable_poly_eval q).analyticAt a).contDiffAt
  have hsum_eq :
      ∑ k ∈ Icc 1 n, iteratedDeriv (k - 1) f a * alphaCoeff n a k / ((k - 1).factorial : ℂ) =
        ∑ j ∈ range n, iteratedDeriv j f a * alphaCoeff n a (j + 1) / (j.factorial : ℂ) := by
    rw [← sum_Icc_one_eq_sum_range]
    exact sum_congr rfl fun k hk ↦ by rw [Nat.sub_add_cancel (mem_Icc.mp hk).1]
  change schwarzDiffFunctional n a f =
    ((n - 1).factorial : ℂ)⁻¹ * iteratedDeriv (n - 1) (f * fun z ↦ q.eval z) a
  rw [schwarzDiffFunctional_def, hsum_eq, iteratedDeriv_mul hf.contDiffAt hq_cont, mul_sum,
    show (n - 1) + 1 = n by omega]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j < n := mem_range.mp hj
  rw [iteratedDeriv_poly_eval,
    alphaCoeff_eq_inv_factorial_mul_iterate_derivative_eval a (by omega : 1 ≤ j + 1) (by omega),
    show n - (j + 1) = n - 1 - j by omega]
  have hbin : (((n - 1).choose j : ℂ) * (j.factorial : ℂ) * ((n - 1 - j).factorial : ℂ)) =
      ((n - 1).factorial : ℂ) := by
    simpa [Nat.cast_mul, show n - (j + 1) = n - 1 - j by omega] using
      congrArg (Nat.cast : ℕ → ℂ)
        (choose_mul_factorial_sub_eq (n := n) (k := j + 1) (by omega) (by omega))
  field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : ((n - 1).factorial : ℂ) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : (j.factorial : ℂ) ≠ 0),
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : ((n - 1 - j).factorial : ℂ) ≠ 0)]
  linear_combination -(iteratedDeriv j f a * (derivative^[n - 1 - j] q).eval a) * hbin

private lemma circleIntegral_eq_zero_of_differentiableOn_closedBall {a : ℂ} {r : ℝ} (hr : 0 < r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.closedBall a r)) :
    (∮ z in C(a, r), f z) = 0 := by
  have hdiff : DifferentiableOn ℂ (fun z : ℂ ↦ (z - a) * f z) (Metric.closedBall a r) :=
    ((differentiable_id.sub (differentiable_const a)).differentiableOn).mul hf
  have hci := hdiff.circleIntegral_one_div_sub_center_pow_smul hr 0
  simp only [zero_add, pow_one, smul_eq_mul, iteratedDeriv_zero, sub_self, zero_mul,
    mul_zero] at hci
  rw [← hci]
  refine circleIntegral.integral_congr hr.le fun z hz ↦ ?_
  have hza : z - a ≠ 0 := sub_ne_zero.mpr (by
    rintro rfl; simp only [Metric.mem_sphere, dist_self] at hz; exact hr.ne hz)
  field_simp [hza]

/-- **Cauchy circle integral representation (lines 1059–1072)**: for `1 ≤ n`, `r > 0`, and `f`
complex-differentiable on `Metric.closedBall a r`,
`\mathcal{L}_n^a(f) = \frac{i}{4\pi} \oint_{|z-a|=r} f(z) \left(\frac{z+a}{z-a}\right)^n dz`. -/
theorem schwarzDiffFunctional_eq_circleIntegral {n : ℕ} (hn : 1 ≤ n) (a : ℂ) {r : ℝ} (hr : 0 < r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.closedBall a r)) :
    schwarzDiffFunctional n a f =
      (Complex.I / (4 * Real.pi)) * ∮ z in C(a, r), f z * ((z + a) / (z - a)) ^ n := by
  rw [schwarzDiffFunctional_eq_inv_factorial_mul_iteratedDeriv hn a
    (hf.analyticAt (Metric.closedBall_mem_nhds a hr))]
  let q : ℂ[X] := schwarzQBinomPoly n a
  have hci := (hf.mul (differentiable_poly_eval q).differentiableOn)
    |>.circleIntegral_one_div_sub_center_pow_smul hr (n - 1)
  rw [show n - 1 + 1 = n by omega] at hci
  have h2pi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
      Complex.I_ne_zero
  have hfac : ((n - 1).factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hstep1 :
      ((n - 1).factorial : ℂ)⁻¹ * iteratedDeriv (n - 1) (fun z ↦ f z * q.eval z) a =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
          ∮ z in C(a, r), (1 / (z - a) ^ n) • (f z * q.eval z) := by
    have hfun1 : (fun z ↦ f z * q.eval z) = (f * fun x ↦ q.eval x) := rfl
    have hfun2 :
        (fun z ↦ (1 / (z - a) ^ n) • (f z * q.eval z)) =
          fun z ↦ (1 / (z - a) ^ n) • (f * fun x ↦ q.eval x) z := rfl
    rw [hfun1, hfun2, hci, smul_eq_mul]
    field_simp [h2pi, hfac]
  rw [hstep1]
  have hq_id : ∀ z : ℂ, 2 * q.eval z = (z - a) ^ n - (z + a) ^ n := by
    intro z
    have h2q := congrArg (eval z) (two_mul_schwarzQBinomPoly hn a)
    simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_C, eval_neg] at h2q
    rwa [show (-1 : ℂ) ^ n * (-z - a) ^ n = (z + a) ^ n by rw [← mul_pow]; congr 1; ring] at h2q
  have hcongr :
      (∮ z in C(a, r), (1 / (z - a) ^ n) • (f z * q.eval z)) =
        ∮ z in C(a, r),
          ((1 / 2 : ℂ) * f z + (-(1 / 2 : ℂ)) * (f z * ((z + a) / (z - a)) ^ n)) := by
    refine circleIntegral.integral_congr hr.le fun z hz ↦ ?_
    have hza : z - a ≠ 0 := sub_ne_zero.mpr (by
      rintro rfl; simp only [Metric.mem_sphere, dist_self] at hz; exact hr.ne hz)
    have hq_z := hq_id z
    rw [smul_eq_mul, div_pow]; field_simp [hza]
    calc f z * q.eval z * 2 = f z * (2 * q.eval z) := by ring
      _ = f z * ((z - a) ^ n - (z + a) ^ n) := by rw [hq_z]
      _ = _ := by ring
  have hint1 : CircleIntegrable (fun z : ℂ ↦ (1 / 2 : ℂ) * f z) a r :=
    ((hf.continuousOn.mono Metric.sphere_subset_closedBall).const_smul (1 / 2 : ℂ)).circleIntegrable
      hr.le
  have hint2 :
      CircleIntegrable (fun z : ℂ ↦ (-(1 / 2 : ℂ)) * (f z * ((z + a) / (z - a)) ^ n)) a r := by
    refine ContinuousOn.circleIntegrable hr.le
      (continuousOn_const.mul ((hf.continuousOn.mono Metric.sphere_subset_closedBall).mul
        (ContinuousOn.pow ((continuous_id.add continuous_const).continuousOn.div
          (continuous_id.sub continuous_const).continuousOn fun z hz ↦
            sub_ne_zero.mpr (by
              rintro rfl
              simp only [Metric.mem_sphere, id_eq, dist_self] at hz
              exact hr.ne hz)) n)))
  rw [hcongr, circleIntegral.integral_add hint1 hint2, circleIntegral.integral_const_mul,
    circleIntegral.integral_const_mul,
    circleIntegral_eq_zero_of_differentiableOn_closedBall hr hf, mul_zero, zero_add]
  have hI_const :
      (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (-(1 / 2 : ℂ)) = Complex.I / (4 * Real.pi) := by
    field_simp [h2pi]; rw [Complex.I_sq]; ring
  rw [← mul_assoc, hI_const]

/-- Specialization of `schwarzDiffFunctional_eq_circleIntegral` to the circle `|z - a| = 2|a|`
for `a ≠ 0` (line 1070). -/
theorem schwarzDiffFunctional_eq_circleIntegral_two_mul_norm {n : ℕ} (hn : 1 ≤ n)
    {a : ℂ} (ha : a ≠ 0) {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (Metric.closedBall a (2 * ‖a‖))) :
    schwarzDiffFunctional n a f =
      (Complex.I / (4 * Real.pi)) *
        ∮ z in C(a, 2 * ‖a‖), f z * ((z + a) / (z - a)) ^ n :=
  schwarzDiffFunctional_eq_circleIntegral hn a (mul_pos two_pos (norm_pos_iff.mpr ha)) hf

private lemma iteratedDeriv_inv_sub (z : ℂ) (m : ℕ) :
    ∀ {x : ℂ}, x ≠ z →
      iteratedDeriv m (fun w : ℂ ↦ (z - w)⁻¹) x = (m.factorial : ℂ) / (z - x) ^ (m + 1) := by
  induction m with
  | zero => intro x _; simp
  | succ m ih =>
    intro x hxz
    rw [iteratedDeriv_succ]
    have hev : (fun w : ℂ ↦ (m.factorial : ℂ) / (z - w) ^ (m + 1)) =ᶠ[𝓝 x]
        iteratedDeriv m (fun w : ℂ ↦ (z - w)⁻¹) := by
      filter_upwards [isOpen_ne.mem_nhds hxz] with w hw; exact (ih hw).symm
    have hzx : z - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxz)
    have hpow_ne : (z - x) ^ (m + 1) ≠ 0 := pow_ne_zero _ hzx
    have hderiv :
        HasDerivAt (fun w : ℂ ↦ (m.factorial : ℂ) / (z - w) ^ (m + 1))
          (((m + 1).factorial : ℂ) / (z - x) ^ (m + 2)) x := by
      have hsub : HasDerivAt (fun w : ℂ ↦ z - w) (-1 : ℂ) x := by
        simpa using (hasDerivAt_id x).const_sub z
      refine ((hasDerivAt_const x (m.factorial : ℂ)).div (hsub.pow (m + 1)) hpow_ne).congr_deriv ?_
      simp only [Pi.pow_apply, Nat.add_sub_cancel]
      rw [Nat.factorial_succ, Nat.cast_mul, show m + 2 = (m + 1) + 1 by omega, pow_succ]
      field_simp [hzx, hpow_ne]
      have hpow_eq : (z - x) ^ (m + 1 + 1) = (z - x) ^ (2 + m) := by congr 1; omega
      rw [hpow_eq]; ring
    rw [← Filter.EventuallyEq.deriv_eq hev, hderiv.deriv]

/-- **Cauchy–Stieltjes resolvent identity (`\eqref{Cauchy.integral}`, line 1080)**: for `z ≠ a` and
`1 ≤ n`, `\mathcal{L}_n^a((z - x)⁻¹) = \sum_{k=1}^n \alpha_k / (z - a)^k`. -/
theorem schwarzDiffFunctional_inv_sub {n : ℕ} (hn : 1 ≤ n) {z a : ℂ} (hza : z ≠ a) :
    schwarzDiffFunctional n a (fun x ↦ (z - x)⁻¹) =
      ∑ k ∈ Icc 1 n, alphaCoeff n a k / (z - a) ^ k := by
  have _ := hn
  rw [schwarzDiffFunctional_def]
  refine sum_congr rfl fun k hk ↦ ?_
  have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
  rw [iteratedDeriv_inv_sub z (k - 1) hza.symm, show k - 1 + 1 = k by omega]
  field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : ((k - 1).factorial : ℂ) ≠ 0)]

/-- Rational form of `schwarzDiffFunctional_inv_sub`: for `1 ≤ n` and `z ≠ a`,
`\mathcal{L}_n^a((z - x)⁻¹) = q(z) / (z - a)^n`. -/
theorem schwarzDiffFunctional_inv_sub_eq_eval_div {n : ℕ} (hn : 1 ≤ n) {z a : ℂ} (hza : z ≠ a) :
    schwarzDiffFunctional n a (fun x ↦ (z - x)⁻¹) =
      (schwarzQBinomPoly n a).eval z / (z - a) ^ n := by
  rw [schwarzDiffFunctional_inv_sub hn hza, eval_schwarzQBinomPoly_div hn a hza]

/-- **Moment matching (`\eqref{moments.functional}`, line 1086)**: for all `m : ℕ`,
`\mathcal{L}_n^a(X^m) = s_m`. -/
theorem schwarzPolyFunctional_X_pow {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (a : K) (m : ℕ) :
    schwarzPolyFunctional n a (X ^ m) = momentS n a m := by
  rw [schwarzPolyFunctional_apply, momentS_eq_sum_alphaCoeff,
    ← sum_subset (Icc_subset_Icc_right (min_le_left n (m + 1)))]
  · refine sum_congr rfl fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hkm : k - 1 ≤ m := by have := (mem_Icc.mp hk).2; omega
    rw [iterate_derivative_X_pow, ite_eq_left hkm, eval_mul, eval_C, eval_pow, eval_X,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
      show m - (k - 1) = m + 1 - k by omega]
    field_simp [(Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _) : ((k - 1).factorial : K) ≠ 0)]
  · intro k hk hnot
    have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
    have hkn : k ≤ n := (mem_Icc.mp hk).2
    rw [mem_Icc, not_and, not_le] at hnot
    have hmin := hnot hk1
    have hlt : m < k - 1 := by
      cases le_total n (m + 1) with
      | inl h => rw [min_eq_left h] at hmin; omega
      | inr h => rw [min_eq_right h] at hmin; omega
    rw [iterate_derivative_X_pow, ite_eq_right (not_le.mpr hlt), eval_zero, zero_mul, zero_div]

/-- Identification of `schwarzPolyFunctional n a` with
`Polynomial.momentFunctional (momentS n a)`. -/
theorem schwarzPolyFunctional_eq_momentFunctional {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (a : K) :
    schwarzPolyFunctional n a = Polynomial.momentFunctional (momentS n a) := by
  rw [Polynomial.linearMap_ext_X_pow]
  intro m; rw [schwarzPolyFunctional_X_pow, Polynomial.momentFunctional_X_pow]

/-- Identification of `schwarzHankelMatrix` with `Polynomial.hankelMatrix` of
`schwarzPolyFunctional n a`. -/
theorem schwarzHankelMatrix_eq_hankelMatrix_functional {K : Type*} [Field K] [CharZero K]
    (n : ℕ) (a : K) (m : ℕ) :
    schwarzHankelMatrix n a m = Polynomial.hankelMatrix (schwarzPolyFunctional n a) m := by
  rw [schwarzHankelMatrix_eq_hankelMatrix, schwarzPolyFunctional_eq_momentFunctional]

end LinearFunctional

/-! ### 2. Shifted Hankel minors `D'_m(R)` -/

section ShiftedHankel

/-- The `m × m` shifted Hankel moment matrix (`\eqref{shifted.Hankel.determinant}`, line 1181),
replacing the last column `j = m - 1` of `schwarzHankelMatrix` by `s_{i + m}`. -/
def shiftedSchwarzHankelMatrix {R : Type*} [Ring R] (n : ℕ) (a : R) (m : ℕ) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j : Fin m ↦ momentS n a (if j.1 + 1 = m then i.1 + m else i.1 + j.1)

/-- Definitional unfolding of `shiftedSchwarzHankelMatrix`. -/
theorem shiftedSchwarzHankelMatrix_def {R : Type*} [Ring R] (n : ℕ) (a : R) (m : ℕ) :
    shiftedSchwarzHankelMatrix n a m =
      Matrix.of fun i j : Fin m ↦ momentS n a (if j.1 + 1 = m then i.1 + m else i.1 + j.1) := rfl

@[simp, grind =]
theorem shiftedSchwarzHankelMatrix_apply {R : Type*} [Ring R] (n : ℕ) (a : R) (m : ℕ)
    (i j : Fin m) :
    shiftedSchwarzHankelMatrix n a m i j =
      momentS n a (if j.1 + 1 = m then i.1 + m else i.1 + j.1) := rfl

/-- The `m × m` shifted Hankel determinant `D'_m(R) = det (shiftedSchwarzHankelMatrix n a m)`. -/
def shiftedSchwarzHankelDet {R : Type*} [CommRing R] (n : ℕ) (a : R) (m : ℕ) : R :=
  (shiftedSchwarzHankelMatrix n a m).det

/-- Definitional unfolding of `shiftedSchwarzHankelDet`. -/
theorem shiftedSchwarzHankelDet_def {R : Type*} [CommRing R] (n : ℕ) (a : R) (m : ℕ) :
    shiftedSchwarzHankelDet n a m = (shiftedSchwarzHankelMatrix n a m).det := rfl

/-- The `m × m` shifted `\alpha`-Hankel matrix (`\eqref{Hankel.determinants.222}`, line 1196),
replacing the last row `i = m - 1` of `alphaHankelMatrix` by `\alpha_{m + 1 + j}`. -/
def shiftedAlphaHankelMatrix {R : Type*} [Ring R] (n : ℕ) (a : R) (m : ℕ) :
    Matrix (Fin m) (Fin m) R :=
  Matrix.of fun i j : Fin m ↦
    alphaCoeff n a (if i.1 + 1 = m then m + 1 + j.1 else i.1 + j.1 + 1)

/-- Definitional unfolding of `shiftedAlphaHankelMatrix`. -/
theorem shiftedAlphaHankelMatrix_def {R : Type*} [Ring R] (n : ℕ) (a : R) (m : ℕ) :
    shiftedAlphaHankelMatrix n a m =
      Matrix.of fun i j : Fin m ↦
        alphaCoeff n a (if i.1 + 1 = m then m + 1 + j.1 else i.1 + j.1 + 1) := rfl

@[simp, grind =]
theorem shiftedAlphaHankelMatrix_apply {R : Type*} [Ring R] (n : ℕ) (a : R) (m : ℕ)
    (i j : Fin m) :
    shiftedAlphaHankelMatrix n a m i j =
      alphaCoeff n a (if i.1 + 1 = m then m + 1 + j.1 else i.1 + j.1 + 1) := rfl

private lemma momentS_eq_sum_Icc_succ {R : Type*} [CommRing R] (n : ℕ) (a : R) (m : ℕ) :
    momentS n a m =
      ∑ k ∈ Icc 1 (m + 1), a ^ (m + 1 - k) * (m.choose (k - 1) : R) * alphaCoeff n a k := by
  rw [momentS_eq_sum_alphaCoeff, ← sum_subset (Icc_subset_Icc_right (min_le_right n (m + 1)))]
  intro k hk hnot
  have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
  have hkm : k ≤ m + 1 := (mem_Icc.mp hk).2
  rw [mem_Icc, not_and, not_le] at hnot
  have hmin := hnot hk1
  have hlt : n < k := by
    cases le_total n (m + 1) with
    | inl h => rw [min_eq_left h] at hmin; omega
    | inr h => rw [min_eq_right h] at hmin; omega
  rw [alphaCoeff_eq_zero_of_lt a hlt, mul_zero]

private lemma sum_sum_alphaCoeff_eq_momentS {R : Type*} [CommRing R] (n : ℕ) (a : R) (i j : ℕ) :
    ∑ p ∈ range (i + 1), ∑ q ∈ range (j + 1),
      a ^ (i - p) * (i.choose p : R) * (a ^ (j - q) * (j.choose q : R)) *
        alphaCoeff n a (p + q + 1) =
    momentS n a (i + j) := by
  rw [momentS_eq_sum_Icc_succ, ← Finset.Ico_add_one_right_eq_Icc, ← Nat.Ico_zero_eq_range,
    show (1 : ℕ) = 0 + 1 by rfl,
    ← sum_Ico_add' (fun k : ℕ ↦
      a ^ (i + j + 1 - k) * ((i + j).choose (k - 1) : R) * alphaCoeff n a k)
      0 (i + j + 1) 1]
  simp only [Nat.Ico_zero_eq_range, zero_add]
  have hrange :
      ∑ r ∈ range (i + j + 1),
          a ^ (i + j + 1 - (r + 1)) * ((i + j).choose (r + 1 - 1) : R) * alphaCoeff n a (r + 1) =
        ∑ r ∈ range (i + j + 1), ∑ pq ∈ antidiagonal r,
          a ^ (i + j - r) * (i.choose pq.1 : R) * (j.choose pq.2 : R) * alphaCoeff n a (r + 1) := by
    refine sum_congr rfl fun r _ ↦ ?_
    simp only [Nat.add_sub_cancel]
    rw [show i + j + 1 - (r + 1) = i + j - r by omega,
      Nat.add_choose_eq, Nat.cast_sum, mul_sum, sum_mul]
    exact sum_congr rfl fun pq _ ↦ by rw [Nat.cast_mul]; ring
  rw [hrange, ← sum_product', sum_sigma']
  have hfilter :
      ∑ x ∈ (range (i + j + 1)).sigma antidiagonal,
          a ^ (i + j - x.1) * (i.choose x.2.1 : R) * (j.choose x.2.2 : R) *
            alphaCoeff n a (x.1 + 1) =
        ∑ x ∈ ((range (i + j + 1)).sigma antidiagonal).filter
            (fun x ↦ x.2.1 ≤ i ∧ x.2.2 ≤ j),
          a ^ (i + j - x.1) * (i.choose x.2.1 : R) * (j.choose x.2.2 : R) *
            alphaCoeff n a (x.1 + 1) := by
    rw [Finset.sum_filter]
    refine sum_congr rfl fun x _ ↦ ?_
    split_ifs with hpq
    · rfl
    · rcases not_and_or.mp hpq with hi | hj
      · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hi)]; simp
      · rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hj)]; simp
  rw [hfilter]
  refine sum_bij (fun pq _ ↦ ⟨pq.1 + pq.2, pq⟩) ?_ ?_ ?_ ?_
  · intro pq hpq; rw [mem_product, mem_range, mem_range] at hpq
    rw [mem_filter, mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal]
    dsimp only
    exact ⟨⟨by omega, rfl⟩, by omega, by omega⟩
  · intro _ _ _ _ h; injection h
  · intro x hx; rw [mem_filter, mem_sigma, mem_range, HasAntidiagonal.mem_antidiagonal] at hx
    exact ⟨x.2, mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩,
      Sigma.ext hx.1.2 (by simp)⟩
  · intro pq hpq; rw [mem_product, mem_range, mem_range] at hpq
    have hpow : a ^ (i - pq.1) * a ^ (j - pq.2) = a ^ (i + j - (pq.1 + pq.2)) := by
      rw [← pow_add]; congr 1; omega
    linear_combination ((i.choose pq.1 : R) * (j.choose pq.2 : R) *
      alphaCoeff n a (pq.1 + pq.2 + 1)) * hpow

private def shiftedRowCoeff {R : Type*} [CommRing R] (a : R) (m r : ℕ) : R :=
  (m.choose r : R) * (-a) ^ (m - r) +
    a * (m : R) * ((m - 1).choose r : R) * (-a) ^ (m - 1 - r)

private lemma X_pow_add_sum_shiftedRowCoeff_eq {R : Type*} [CommRing R] (a : R)
    {m : ℕ} (hm : 1 ≤ m) :
    X ^ m + ∑ r ∈ range (m - 1), C (shiftedRowCoeff a m r) * X ^ r =
      (X - C a) ^ m + C (a * (m : R)) * (X - C a) ^ (m - 1) := by
  have hbin1 : (X - C a) ^ m =
      ∑ r ∈ range (m + 1), C ((m.choose r : R) * (-a) ^ (m - r)) * X ^ r := by
    rw [sub_eq_add_neg, add_pow]
    refine sum_congr rfl fun r _ ↦ ?_
    simp only [C_mul, C_pow, C_neg, ← C_eq_natCast]; ring
  have hbin2 : C (a * (m : R)) * (X - C a) ^ (m - 1) =
      (∑ r ∈ range (m - 1),
          C (a * (m : R) * ((m - 1).choose r : R) * (-a) ^ (m - 1 - r)) * X ^ r) +
        C (a * (m : R)) * X ^ (m - 1) := by
    rw [sub_eq_add_neg, add_pow, mul_sum, show m = (m - 1) + 1 by omega, sum_range_succ]
    congr 1
    · refine sum_congr rfl fun r _ ↦ ?_
      simp only [C_mul, C_pow, C_neg, ← C_eq_natCast]; ring
    · simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one]
  have hm1 : m + 1 = (m - 1 + 1) + 1 := by omega
  have hch_m : (m.choose (m - 1) : R) = (m : R) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
    simp [Nat.choose_succ_self_right]
  rw [hbin1, hbin2, hm1, sum_range_succ, sum_range_succ]
  simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one,
    show m - (m - 1) = 1 by omega, pow_one, hch_m, show m - 1 + 1 = m by omega]
  have hmid0 : C ((m : R) * -a) * X ^ (m - 1) + C (a * (m : R)) * X ^ (m - 1) = 0 := by
    rw [← add_mul, ← map_add]; simp [mul_comm]
  have hsum :
      ∑ r ∈ range (m - 1),
          (C ((m.choose r : R) * (-a) ^ (m - r)) * X ^ r +
            C (a * (m : R) * ((m - 1).choose r : R) * (-a) ^ (m - 1 - r)) * X ^ r) =
        ∑ r ∈ range (m - 1), C (shiftedRowCoeff a m r) * X ^ r := by
    refine sum_congr rfl fun r _ ↦ ?_
    simp only [shiftedRowCoeff, map_add, add_mul]
  calc X ^ m + ∑ r ∈ range (m - 1), C (shiftedRowCoeff a m r) * X ^ r
      = (∑ r ∈ range (m - 1),
          (C ((m.choose r : R) * (-a) ^ (m - r)) * X ^ r +
            C (a * (m : R) * ((m - 1).choose r : R) * (-a) ^ (m - 1 - r)) * X ^ r)) +
          X ^ m + (C ((m : R) * -a) * X ^ (m - 1) + C (a * (m : R)) * X ^ (m - 1)) := by
        rw [hsum, hmid0]; ring
    _ = _ := by
      simp only [sum_add_distrib, map_neg, map_mul, map_one]
      ring

private def alphaShiftEval {R : Type*} [CommRing R] (n : ℕ) (a : R) : R[X] →ₗ[R] R where
  toFun f := ∑ k ∈ range (f.natDegree + 1), (f.comp (X + C a)).coeff k * alphaCoeff n a (k + 1)
  map_add' f g := by
    let N := max f.natDegree g.natDegree + 1
    have hdeg_X_add_C : (X + C a).natDegree ≤ 1 :=
      (natDegree_add_le X (C a)).trans (by simp [natDegree_X_le])
    have hsum : ∀ p : R[X], p.natDegree < N →
        ∑ k ∈ range (p.natDegree + 1), (p.comp (X + C a)).coeff k * alphaCoeff n a (k + 1) =
          ∑ k ∈ range N, (p.comp (X + C a)).coeff k * alphaCoeff n a (k + 1) := by
      intro p hp
      refine sum_subset (range_mono (by omega)) fun k _ hnot ↦ ?_
      have hdeg : (p.comp (X + C a)).natDegree < k := by
        rw [mem_range, not_lt] at hnot
        have hcomp_le : (p.comp (X + C a)).natDegree ≤ p.natDegree := by
          simpa using (natDegree_comp_le (p := p) (q := X + C a)).trans
            (Nat.mul_le_mul_left p.natDegree hdeg_X_add_C)
        omega
      rw [coeff_eq_zero_of_natDegree_lt hdeg, zero_mul]
    have hfg : (f + g).natDegree < N := lt_of_le_of_lt (natDegree_add_le f g) (by omega)
    rw [hsum (f + g) hfg, hsum f (by omega), hsum g (by omega), ← sum_add_distrib]
    exact sum_congr rfl fun k _ ↦ by simp [add_comp, add_mul]
  map_smul' c f := by
    simp only [RingHom.id_apply, smul_eq_mul, smul_eq_C_mul, C_mul_comp, coeff_C_mul, mul_sum]
    have hdeg_X_add_C : (X + C a).natDegree ≤ 1 :=
      (natDegree_add_le X (C a)).trans (by simp [natDegree_X_le])
    have hsub :
        ∑ k ∈ range ((C c * f).natDegree + 1),
            c * (f.comp (X + C a)).coeff k * alphaCoeff n a (k + 1) =
          ∑ k ∈ range (f.natDegree + 1),
            c * (f.comp (X + C a)).coeff k * alphaCoeff n a (k + 1) := by
      refine sum_subset (range_mono (Nat.add_le_add_right (natDegree_C_mul_le c f) 1))
        fun k _ hnot ↦ ?_
      rw [mem_range, not_lt] at hnot
      have hdeg : ((C c * f).comp (X + C a)).natDegree < k := by
        have hcomp_le : ((C c * f).comp (X + C a)).natDegree ≤ (C c * f).natDegree := by
          simpa using (natDegree_comp_le (p := C c * f) (q := X + C a)).trans
            (Nat.mul_le_mul_left (C c * f).natDegree hdeg_X_add_C)
        omega
      rw [← coeff_C_mul, ← C_mul_comp, coeff_eq_zero_of_natDegree_lt hdeg, zero_mul]
    rw [hsub]
    exact sum_congr rfl fun k _ ↦ by ring

private lemma alphaShiftEval_X_pow {R : Type*} [CommRing R] (n : ℕ) (a : R) (d : ℕ) :
    alphaShiftEval n a (X ^ d) = momentS n a d := by
  by_cases hnt : Nontrivial R
  · dsimp only [alphaShiftEval, LinearMap.coe_mk, AddHom.coe_mk]
    rw [natDegree_X_pow d, momentS_eq_sum_Icc_succ, ← Finset.Ico_add_one_right_eq_Icc,
      ← Nat.Ico_zero_eq_range, show (1 : ℕ) = 0 + 1 by rfl,
      ← sum_Ico_add' (fun k : ℕ ↦ a ^ (d + 1 - k) * (d.choose (k - 1) : R) * alphaCoeff n a k)
        0 (d + 1) 1, Nat.Ico_zero_eq_range]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkd : k ≤ d := Nat.lt_succ_iff.mp (mem_range.mp hk)
    simp only [Nat.add_sub_cancel, zero_add, X_pow_comp, add_pow, finsetSum_coeff, ← C_pow,
      ← C_eq_natCast, coeff_mul_C, coeff_X_pow]
    rw [sum_eq_single k]
    · simp [show d + 1 - (k + 1) = d - k by omega, mul_comm]
    · intro r _ hrk; simp [hrk.symm]
    · intro hmem; exact absurd hk hmem
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact Subsingleton.elim _ _

private lemma alphaShiftEval_sub_C_mul_X_pow {R : Type*} [CommRing R] (n : ℕ) (a : R) (r j : ℕ) :
    alphaShiftEval n a ((X - C a) ^ r * X ^ j) =
      ∑ q ∈ range (j + 1), a ^ (j - q) * (j.choose q : R) * alphaCoeff n a (r + q + 1) := by
  dsimp only [alphaShiftEval, LinearMap.coe_mk, AddHom.coe_mk]
  have hcomp : ((X - C a) ^ r * X ^ j).comp (X + C a) =
      ∑ q ∈ range (j + 1), C (a ^ (j - q) * (j.choose q : R)) * X ^ (r + q) := by
    rw [mul_comp, pow_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right, X_pow_comp,
      add_pow, mul_sum]
    refine sum_congr rfl fun q _ ↦ ?_
    rw [C_mul, C_pow, pow_add]; simp [mul_comm, mul_left_comm, mul_assoc]
  have hdeg_X_add_C : (X + C a).natDegree ≤ 1 :=
    (natDegree_add_le X (C a)).trans (by simp [natDegree_X_le])
  have hdeg_sub : (X - C a).natDegree ≤ 1 :=
    (natDegree_sub_le X (C a)).trans (by simp [natDegree_X_le])
  have hdeg_pow : ((X - C a) ^ r).natDegree ≤ r := by
    simpa using (natDegree_pow_le (p := X - C a) (n := r)).trans (Nat.mul_le_mul_left r hdeg_sub)
  have hdeg0 : ((X - C a) ^ r * X ^ j).natDegree ≤ r + j :=
    (natDegree_mul_le).trans (Nat.add_le_add hdeg_pow (natDegree_X_pow_le j))
  have hsub1 :
      ∑ k ∈ range (((X - C a) ^ r * X ^ j).natDegree + 1),
          (((X - C a) ^ r * X ^ j).comp (X + C a)).coeff k * alphaCoeff n a (k + 1) =
        ∑ k ∈ range (r + j + 1),
          (((X - C a) ^ r * X ^ j).comp (X + C a)).coeff k * alphaCoeff n a (k + 1) := by
    refine sum_subset (range_mono (by omega)) fun k _ hnot ↦ ?_
    rw [mem_range, not_lt] at hnot
    have hcomp_le :
        (((X - C a) ^ r * X ^ j).comp (X + C a)).natDegree ≤
          ((X - C a) ^ r * X ^ j).natDegree := by
      have h1 := (natDegree_comp_le (p := (X - C a) ^ r * X ^ j) (q := X + C a)).trans
        (Nat.mul_le_mul_left _ hdeg_X_add_C)
      rwa [mul_one] at h1
    rw [coeff_eq_zero_of_natDegree_lt (by omega), zero_mul]
  rw [hsub1, ← sum_subset (filter_subset (fun k : ℕ ↦ r ≤ k) (range (r + j + 1)))]
  · refine (sum_bij (fun q _ ↦ r + q) ?_ ?_ ?_ ?_).symm
    · intro q hq; rw [mem_range] at hq; exact mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
    · intro _ _ _ _ h; omega
    · intro k hk
      obtain ⟨hk_lt, hkr⟩ := mem_filter.mp hk
      rw [mem_range] at hk_lt
      exact ⟨k - r, mem_range.mpr (by omega), by omega⟩
    · intro q hq
      rw [hcomp, finsetSum_coeff, sum_eq_single q]
      · simp only [coeff_C_mul, coeff_X_pow, ↓reduceIte, mul_one]
      · intro q' _ hq'; rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]
      · intro hmem; exact absurd hq hmem
  · intro k hk hnot
    rw [mem_range] at hk
    have hlt : k < r := by
      by_contra hge; exact hnot (mem_filter.mpr ⟨mem_range.mpr hk, not_lt.mp hge⟩)
    rw [hcomp, finsetSum_coeff, sum_eq_zero]
    · rw [zero_mul]
    · intro q _; rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero]

private lemma sum_alphaCoeff_shifted_row {R : Type*} [CommRing R] (n : ℕ) (a : R)
    {m : ℕ} (hm : 1 ≤ m) (j : ℕ) :
    ∑ q ∈ range (j + 1), a ^ (j - q) * (j.choose q : R) *
      (alphaCoeff n a (m + 1 + q) + a * (m : R) * alphaCoeff n a (m + q)) =
    momentS n a (m + j) +
      ∑ r ∈ range (m - 1), shiftedRowCoeff a m r * momentS n a (r + j) := by
  have hid := congrArg (fun p : R[X] ↦ alphaShiftEval n a (p * X ^ j))
    (X_pow_add_sum_shiftedRowCoeff_eq a hm)
  rw [add_mul, sum_mul, map_add, map_sum, ← pow_add, alphaShiftEval_X_pow,
    add_mul, mul_assoc (C (a * (m : R))), map_add,
    alphaShiftEval_sub_C_mul_X_pow,
    show C (a * (m : R)) * ((X - C a) ^ (m - 1) * X ^ j) =
      (a * (m : R)) • ((X - C a) ^ (m - 1) * X ^ j) by rw [smul_eq_C_mul],
    map_smul, smul_eq_mul, alphaShiftEval_sub_C_mul_X_pow, mul_sum, ← sum_add_distrib] at hid
  have hsum_l :
      ∑ r ∈ range (m - 1), alphaShiftEval n a (C (shiftedRowCoeff a m r) * X ^ r * X ^ j) =
        ∑ r ∈ range (m - 1), shiftedRowCoeff a m r * momentS n a (r + j) := by
    refine sum_congr rfl fun r _ ↦ ?_
    rw [mul_assoc, ← pow_add, ← smul_eq_C_mul, map_smul, smul_eq_mul, alphaShiftEval_X_pow]
  rw [hsum_l] at hid
  rw [hid]
  refine sum_congr rfl fun q _ ↦ ?_
  rw [show m - 1 + q + 1 = m + q by omega, show m + 1 + q = m + q + 1 by omega]
  ring

/-- **Lemma (`\eqref{Hankel.determinants.222}`, line 1195)**: for `1 ≤ m`,
`shiftedSchwarzHankelDet n a m =`
`(shiftedAlphaHankelMatrix n a m).det + a * m * schwarzHankelDet n a m`. -/
theorem shiftedSchwarzHankelDet_eq_det_shiftedAlphaHankelMatrix_add {R : Type*} [CommRing R]
    (n : ℕ) (a : R) {m : ℕ} (hm : 1 ≤ m) :
    shiftedSchwarzHankelDet n a m =
      (shiftedAlphaHankelMatrix n a m).det + a * (m : R) * schwarzHankelDet n a m := by
  let L : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun i p ↦ if p.1 ≤ i.1 then a ^ (i.1 - p.1) * (i.1.choose p.1 : R) else 0
  let L' : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun i p ↦
      if i.1 + 1 = m then (if p.1 + 1 = m then 1 else 0)
      else if p.1 ≤ i.1 then a ^ (i.1 - p.1) * (i.1.choose p.1 : R) else 0
  let U : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun j p ↦
      if j = p then 1
      else if j.1 + 1 = m ∧ p.1 < m - 1 then shiftedRowCoeff a m p.1
      else 0
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L fun i j hij ↦ by
      have hlt : i.1 < j.1 := OrderDual.ofDual_lt_ofDual.mp hij
      simp only [L, Matrix.of_apply, show ¬ j.1 ≤ i.1 by omega, ↓reduceIte]]
    exact Finset.prod_eq_one fun i _ ↦ by simp [L]
  have hL'_det : L'.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L' fun i j hij ↦ by
      have : i.1 < j.1 := OrderDual.ofDual_lt_ofDual.mp hij
      simp only [L', Matrix.of_apply]; split_ifs <;> first | omega | rfl]
    exact Finset.prod_eq_one fun i _ ↦ by by_cases hi : i.1 + 1 = m <;> simp [L', hi]
  have hU_det : U.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular U fun i j hij ↦ by
      have hlt : i.1 < j.1 := OrderDual.ofDual_lt_ofDual.mp hij
      have hne : i ≠ j := fun h ↦ by subst h; omega
      simp only [U, Matrix.of_apply, hne, ↓reduceIte]; split_ifs <;> first | omega | rfl]
    exact Finset.prod_eq_one fun i _ ↦ by simp [U]
  let M : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun i j : Fin m ↦
      if i.1 + 1 = m then
        alphaCoeff n a (m + 1 + j.1) + a * (m : R) * alphaCoeff n a (m + j.1)
      else alphaCoeff n a (i.1 + j.1 + 1)
  have hM_det : M.det =
      (shiftedAlphaHankelMatrix n a m).det + a * (m : R) * (alphaHankelMatrix n a m).det := by
    let ilast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
    have hM_upd : M = (shiftedAlphaHankelMatrix n a m).updateRow ilast
        ((shiftedAlphaHankelMatrix n a m) ilast +
          (a * (m : R)) • (alphaHankelMatrix n a m) ilast) := by
      ext i j; by_cases hi : i = ilast
      · subst hi
        simp only [M, Matrix.of_apply, ilast, Nat.sub_add_cancel hm, ↓reduceIte,
          Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, shiftedAlphaHankelMatrix_apply,
          alphaHankelMatrix_apply, smul_eq_mul]
        have hmj : m - 1 + j.1 + 1 = m + j.1 := by omega
        rw [hmj]
      · have hi_ne : i.1 ≠ m - 1 := fun h ↦ hi (Fin.ext (by dsimp [ilast]; omega))
        have := i.isLt
        have him : i.1 + 1 ≠ m := by omega
        simp [M, hi, him, shiftedAlphaHankelMatrix_apply]
    have hA_upd : (shiftedAlphaHankelMatrix n a m).updateRow ilast
        ((alphaHankelMatrix n a m) ilast) = alphaHankelMatrix n a m := by
      ext i j; by_cases hi : i = ilast
      · subst hi; simp [Matrix.updateRow_self]
      · have hi_ne : i.1 ≠ m - 1 := fun h ↦ hi (Fin.ext (by dsimp [ilast]; omega))
        have := i.isLt
        have him : i.1 + 1 ≠ m := by omega
        simp [hi, him, shiftedAlphaHankelMatrix_apply, alphaHankelMatrix_apply]
    rw [hM_upd, Matrix.det_updateRow_add, Matrix.det_updateRow_smul,
      Matrix.updateRow_eq_self, hA_upd]
  have hmul : L' * M * Lᵀ = U * (shiftedSchwarzHankelMatrix n a m)ᵀ := by
    ext j i; have hi_lt : i.1 < m := i.isLt; have hj_lt : j.1 < m := j.isLt
    rw [Matrix.mul_apply]
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply]
    have hq_sum :
        ∑ q : Fin m, (∑ p : Fin m, L' j p * M p q) * L i q =
          ∑ q ∈ univ.filter (fun q : Fin m ↦ q.1 ≤ i.1),
            (∑ p : Fin m, L' j p * M p q) * (a ^ (i.1 - q.1) * (i.1.choose q.1 : R)) := by
      rw [← sum_subset (subset_univ (univ.filter fun q : Fin m ↦ q.1 ≤ i.1))]
      · refine sum_congr rfl fun q hq ↦ ?_
        have hqi : q.1 ≤ i.1 := (mem_filter.mp hq).2
        simp only [L, Matrix.of_apply, hqi, ↓reduceIte]
      · intro q _ hqnot
        have hqi : ¬ q.1 ≤ i.1 := by simpa using hqnot
        simp only [L, Matrix.of_apply, hqi, ↓reduceIte, mul_zero]
    rw [hq_sum]
    by_cases hjm : j.1 + 1 = m
    · have hcongr :
          ∑ q ∈ univ.filter (fun q : Fin m ↦ q.1 ≤ i.1),
              (∑ p : Fin m, L' j p * M p q) * (a ^ (i.1 - q.1) * (i.1.choose q.1 : R)) =
            ∑ q ∈ range (i.1 + 1),
              a ^ (i.1 - q) * (i.1.choose q : R) *
                (alphaCoeff n a (m + 1 + q) + a * (m : R) * alphaCoeff n a (m + q)) := by
        refine sum_bij (fun (q : Fin m) _ ↦ q.1) ?_ ?_ ?_ ?_
        · intro q hq; rw [mem_range]; have := (mem_filter.mp hq).2; omega
        · intro _ _ _ _ h; exact Fin.ext h
        · intro q hq; rw [mem_range] at hq
          have hqm : q < m := by omega
          exact ⟨⟨q, hqm⟩, mem_filter.mpr ⟨mem_univ _, show q ≤ i.1 by omega⟩, rfl⟩
        · intro q _
          have hrow : (∑ p : Fin m, L' j p * M p q) =
              alphaCoeff n a (m + 1 + q.1) + a * (m : R) * alphaCoeff n a (m + q.1) := by
            rw [sum_eq_single j]
            · simp [L', M, hjm]
            · intro p _ hpj
              simp [L', hjm, show p.1 + 1 ≠ m from fun h ↦ hpj (Fin.ext (by omega))]
            · intro hmem; exact absurd (mem_univ j) hmem
          rw [hrow]; ring
      rw [hcongr, sum_alphaCoeff_shifted_row n a hm i.1]
      have hU_rhs :
          ∑ p : Fin m, U j p * shiftedSchwarzHankelMatrix n a m i p =
            momentS n a (m + i.1) +
              ∑ r ∈ range (m - 1), shiftedRowCoeff a m r * momentS n a (r + i.1) := by
        let ilast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
        have hj_eq : j = ilast := Fin.ext (by dsimp [ilast]; omega)
        subst hj_eq
        rw [← add_sum_erase _ _ (mem_univ ilast)]
        congr 1
        · simp [U, ilast, Nat.sub_add_cancel hm, shiftedSchwarzHankelMatrix_apply, add_comm]
        · refine sum_bij (fun (p : Fin m) _ ↦ p.1) ?_ ?_ ?_ ?_
          · intro p hp
            have hp_ne : p.1 ≠ m - 1 := fun h ↦ (mem_erase.mp hp).1 (Fin.ext h)
            have := p.isLt; rw [mem_range]; omega
          · intro _ _ _ _ h; exact Fin.ext h
          · intro r hr; rw [mem_range] at hr
            have hrm : r < m := by omega
            exact ⟨⟨r, hrm⟩, mem_erase.mpr ⟨Fin.ext_iff.not.mpr (by simp [ilast]; omega),
              mem_univ _⟩, rfl⟩
          · intro p hp
            have hp_ne : p.1 ≠ m - 1 := fun h ↦ (mem_erase.mp hp).1 (Fin.ext h)
            have := p.isLt
            simp [U, ilast, (mem_erase.mp hp).1.symm, Nat.sub_add_cancel hm,
              show p.1 < m - 1 by omega, show p.1 + 1 ≠ m by omega,
              shiftedSchwarzHankelMatrix_apply, add_comm]
      rw [hU_rhs]
    · have hcongr :
          ∑ q ∈ univ.filter (fun q : Fin m ↦ q.1 ≤ i.1),
              (∑ p : Fin m, L' j p * M p q) * (a ^ (i.1 - q.1) * (i.1.choose q.1 : R)) =
            ∑ p ∈ range (j.1 + 1), ∑ q ∈ range (i.1 + 1),
              a ^ (j.1 - p) * (j.1.choose p : R) * (a ^ (i.1 - q) * (i.1.choose q : R)) *
                alphaCoeff n a (p + q + 1) := by
        rw [sum_comm (s := range (j.1 + 1))]
        refine sum_bij (fun (q : Fin m) _ ↦ q.1) ?_ ?_ ?_ ?_
        · intro q hq; rw [mem_range]; have := (mem_filter.mp hq).2; omega
        · intro _ _ _ _ h; exact Fin.ext h
        · intro q hq; rw [mem_range] at hq
          have hqm : q < m := by omega
          exact ⟨⟨q, hqm⟩, mem_filter.mpr ⟨mem_univ _, show q ≤ i.1 by omega⟩, rfl⟩
        · intro q _
          have hrow : (∑ p : Fin m, L' j p * M p q) =
              ∑ p ∈ range (j.1 + 1),
                a ^ (j.1 - p) * (j.1.choose p : R) * alphaCoeff n a (p + q.1 + 1) := by
            rw [← sum_subset (subset_univ (univ.filter fun p : Fin m ↦ p.1 ≤ j.1))]
            · refine sum_bij (fun (p : Fin m) _ ↦ p.1) ?_ ?_ ?_ ?_
              · intro p hp; rw [mem_range]; have := (mem_filter.mp hp).2; omega
              · intro _ _ _ _ h; exact Fin.ext h
              · intro p hp; rw [mem_range] at hp
                have hpm : p < m := by omega
                exact ⟨⟨p, hpm⟩, mem_filter.mpr ⟨mem_univ _, show p ≤ j.1 by omega⟩, rfl⟩
              · intro p hp
                have hpj : p.1 ≤ j.1 := (mem_filter.mp hp).2
                simp only [L', M, Matrix.of_apply, hjm, hpj, ↓reduceIte,
                  show p.1 + 1 ≠ m by omega]
            · intro p _ hpnot
              have hpj : ¬ p.1 ≤ j.1 := by simpa using hpnot
              simp only [L', Matrix.of_apply, hjm, hpj, ↓reduceIte, zero_mul]
          rw [hrow, sum_mul]; exact sum_congr rfl fun p _ ↦ by ring
      rw [hcongr, sum_sum_alphaCoeff_eq_momentS n a j.1 i.1, sum_eq_single j]
      · simp [U, hjm, shiftedSchwarzHankelMatrix_apply, add_comm]
      · intro p _ hpj; simp [U, hpj.symm, hjm]
      · intro hmem; exact absurd (mem_univ j) hmem
  have hdet_eq := congrArg Matrix.det hmul
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hL'_det, hL_det, one_mul, mul_one,
    Matrix.det_mul, Matrix.det_transpose, hU_det, one_mul, hM_det,
    ← det_schwarzHankelMatrix_eq_det_alphaHankelMatrix] at hdet_eq
  rw [shiftedSchwarzHankelDet_def, hdet_eq]

private def shiftedBinomHankelMatrix (K : Type*) [Semiring K] (n m : ℕ) :
    Matrix (Fin m) (Fin m) K :=
  Matrix.of fun i j : Fin m ↦ (n.choose ((if i.1 + 1 = m then m else i.1) + j.1 + 1) : K)

private lemma det_shiftedAlphaHankelMatrix_eq_binom {K : Type*} [Field K]
    (n : ℕ) (a : K) {m : ℕ} (hm : 1 ≤ m) :
    (shiftedAlphaHankelMatrix n a m).det =
      (-1 : K) ^ m * (2 : K) ^ (m * (m - 1) + 1) * a ^ (m ^ 2 + 1) *
        (shiftedBinomHankelMatrix K n m).det := by
  let r : Fin m → ℕ := fun i ↦ if i.1 + 1 = m then m else i.1
  let c : Fin m → ℕ := fun j ↦ j.1
  let B : Matrix (Fin m) (Fin m) K :=
    Matrix.of fun i j : Fin m ↦ (2 * a) ^ c j * shiftedBinomHankelMatrix K n m i j
  have hmat :
      shiftedAlphaHankelMatrix n a m =
        Matrix.of fun i j : Fin m ↦ (-a * (2 * a) ^ r i) * B i j := by
    ext i j
    simp only [shiftedAlphaHankelMatrix_apply, shiftedBinomHankelMatrix, B, Matrix.of_apply, r, c]
    split_ifs
    · rw [alphaCoeff_eq_neg_mul_of_one_le n a (by omega),
        show m + 1 + j.1 - 1 = m + j.1 by omega, show m + 1 + j.1 = m + j.1 + 1 by omega,
        mul_pow, mul_pow, pow_add, pow_add]
      ring
    · rw [alphaCoeff_eq_neg_mul_of_one_le n a (by omega),
        show i.1 + j.1 + 1 - 1 = i.1 + j.1 by omega, mul_pow, mul_pow, pow_add, pow_add]
      ring
  rw [hmat, Matrix.det_mul_column (fun i : Fin m ↦ -a * (2 * a) ^ r i) B,
    show B.det = (∏ j : Fin m, (2 * a) ^ c j) * (shiftedBinomHankelMatrix K n m).det from
      Matrix.det_mul_row (fun j : Fin m ↦ (2 * a) ^ c j) (shiftedBinomHankelMatrix K n m),
    prod_mul_distrib, prod_const, card_fin]
  have hsum_r : ∑ i : Fin m, r i = m * (m - 1) / 2 + 1 := by
    let ilast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
    have hsplit : ∑ i : Fin m, r i = r ilast + ∑ i ∈ univ.erase ilast, r i := by
      rw [← add_sum_erase _ _ (mem_univ ilast)]
    have hrest :
        ∑ i ∈ univ.erase ilast, r i = ∑ i ∈ univ.erase ilast, i.1 := by
      refine sum_congr rfl fun i hi ↦ ?_
      have hi_ne : i.1 ≠ m - 1 := fun h ↦ (mem_erase.mp hi).1 (Fin.ext h)
      have := i.isLt
      simp [r, show i.1 + 1 ≠ m by omega]
    have hbase : ∑ i : Fin m, i.1 = m * (m - 1) / 2 := by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) m, Finset.sum_range_id]
    rw [← add_sum_erase _ _ (mem_univ ilast)] at hbase
    change (m - 1) + ∑ i ∈ univ.erase ilast, i.1 = m * (m - 1) / 2 at hbase
    have hlast : r ilast = m := by simp [r, ilast, Nat.sub_add_cancel hm]
    rw [hsplit, hrest, hlast]; omega
  have hsum_c : ∑ j : Fin m, c j = m * (m - 1) / 2 := by
    dsimp [c]; rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) m, Finset.sum_range_id]
  have heven : 2 * (m * (m - 1) / 2) = m * (m - 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
  have h1 : m + (m * (m - 1) + 1) = m ^ 2 + 1 := by
    cases m with | zero => omega | succ m' => simp only [Nat.add_sub_cancel] at heven ⊢; nlinarith
  have ha : (a ^ m * a ^ (m * (m - 1))) * a = a ^ (m ^ 2 + 1) := by
    rw [← pow_add, ← pow_succ, Nat.add_assoc, h1]
  rw [prod_pow_eq_pow_sum, prod_pow_eq_pow_sum, hsum_r, hsum_c]
  calc ((-a) ^ m * (2 * a) ^ (m * (m - 1) / 2 + 1)) *
          ((2 * a) ^ (m * (m - 1) / 2) * (shiftedBinomHankelMatrix K n m).det)
      = (-1 * a) ^ m * ((2 * a) ^ (m * (m - 1) / 2) * (2 * a) ^ (m * (m - 1) / 2) * (2 * a)) *
          (shiftedBinomHankelMatrix K n m).det := by rw [pow_succ]; ring
    _ = (-1 : K) ^ m * a ^ m * ((2 * a) ^ (2 * (m * (m - 1) / 2)) * (2 * a)) *
          (shiftedBinomHankelMatrix K n m).det := by rw [mul_pow, ← pow_add, ← two_mul]
    _ = (-1 : K) ^ m * a ^ m * (((2 : K) ^ (m * (m - 1)) * a ^ (m * (m - 1))) * (2 * a)) *
          (shiftedBinomHankelMatrix K n m).det := by rw [heven, mul_pow]
    _ = (-1 : K) ^ m * ((2 : K) ^ (m * (m - 1)) * 2) * ((a ^ m * a ^ (m * (m - 1))) * a) *
          (shiftedBinomHankelMatrix K n m).det := by ring
    _ = (-1 : K) ^ m * (2 : K) ^ (m * (m - 1) + 1) * a ^ (m ^ 2 + 1) *
          (shiftedBinomHankelMatrix K n m).det := by
        rw [← pow_succ, ha]

private lemma det_shiftedInvFactorialHankel {K : Type*} [Field K] [CharZero K]
    {m : ℕ} (hm : 1 ≤ m) :
    (Matrix.of fun i j : Fin m ↦
        (((1 + (if i.1 + 1 = m then m else i.1) + j.1).factorial : K))⁻¹).det =
      (2 : K)⁻¹ * (invFactorialHankel K 1 m).det := by
  let r : Fin m → ℕ := fun i ↦ if i.1 + 1 = m then m else i.1
  let H : Matrix (Fin m) (Fin m) K :=
    Matrix.of fun i j : Fin m ↦ (((1 + r i + j.1).factorial : K))⁻¹
  let w : Fin m → K := fun i ↦ ((m + r i).factorial : K)
  let w₀ : Fin m → K := fun i ↦ ((m + i.1).factorial : K)
  let M : Matrix (Fin m) (Fin m) K := Matrix.of fun i j : Fin m ↦ w i * H i j
  let M₀ : Matrix (Fin m) (Fin m) K :=
    Matrix.of fun i j : Fin m ↦ w₀ i * invFactorialHankel K 1 m i j
  let P : Matrix (Fin m) (Fin m) K := M.submatrix id Fin.revPerm
  let P₀ : Matrix (Fin m) (Fin m) K := M₀.submatrix id Fin.revPerm
  have hfac_desc : ∀ a b : ℕ, b ≤ a →
      (a.factorial : K) * (((a - b).factorial : K))⁻¹ = (a.descFactorial b : K) := by
    intro a b hba
    rw [Nat.descFactorial_eq_factorial_mul_choose]
    field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (a - b))]
    have hnat := Nat.choose_mul_factorial_mul_factorial hba
    exact_mod_cast
      (by rw [← hnat]; ring : a.factorial = (a - b).factorial * (b.factorial * a.choose b))
  have hP_det : P.det = (Matrix.vandermonde fun i : Fin m ↦ ((m + r i : ℕ) : K)).det := by
    rw [show P = Matrix.of fun i j : Fin m ↦ (descPochhammer K j.1).eval ((m + r i : ℕ) : K) by
      ext i j; have := j.isLt
      simp only [P, M, H, w, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply, Matrix.of_apply,
        Fin.val_rev]
      rw [show 1 + r i + (m - (j.1 + 1)) = (m + r i) - j.1 by omega,
        hfac_desc (m + r i) j.1 (by omega)]
      exact (descPochhammer_eval_eq_descFactorial K (m + r i) j.1).symm,
      ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ _
        (fun j ↦ descPochhammer_natDegree K j.1) (fun j ↦ monic_descPochhammer K j.1)]
  have hP₀_det : P₀.det = (Matrix.vandermonde fun i : Fin m ↦ ((m + i.1 : ℕ) : K)).det := by
    rw [show P₀ = Matrix.of fun i j : Fin m ↦ (descPochhammer K j.1).eval ((m + i.1 : ℕ) : K) by
      ext i j; have := j.isLt
      simp only [P₀, M₀, w₀, invFactorialHankel_apply, Matrix.submatrix_apply, id_eq,
        Fin.revPerm_apply, Matrix.of_apply, Fin.val_rev]
      rw [show (1 + i.1 + (m - (j.1 + 1)) : ℕ) = (m + i.1) - j.1 by omega,
        hfac_desc (m + i.1) j.1 (by omega)]
      exact (descPochhammer_eval_eq_descFactorial K (m + i.1) j.1).symm,
      ← Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde _ _
        (fun j ↦ descPochhammer_natDegree K j.1) (fun j ↦ monic_descPochhammer K j.1)]
  let ilast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  have huniv : (univ : Finset (Fin m)) = insert ilast (Finset.Iio ilast) := by
    ext x; have := x.isLt
    simp only [mem_univ, mem_insert, mem_Iio, Fin.lt_def, true_iff]
    dsimp [ilast]
    by_cases hx : x.1 = m - 1
    · left; exact Fin.ext hx
    · right; omega
  have hilast_empty : Finset.Ioi ilast = ∅ := by
    ext x; have := x.isLt
    simp only [mem_Ioi, Finset.notMem_empty, Fin.lt_def, ilast, iff_false]; omega
  have hP_ratio :
      P.det * (∏ i ∈ Finset.Iio ilast, ((m - 1 - i.1 : ℕ) : K)) =
        (∏ i ∈ Finset.Iio ilast, ((m - i.1 : ℕ) : K)) * P₀.det := by
    rw [hP_det, hP₀_det, Matrix.det_vandermonde, Matrix.det_vandermonde,
      huniv, prod_insert (by simp), prod_insert (by simp), hilast_empty, prod_empty,
      one_mul, prod_empty, one_mul, ← prod_mul_distrib]
    conv_rhs => rw [← prod_mul_distrib]
    refine prod_congr rfl fun i hi ↦ ?_
    have hi_lt : i.1 < m - 1 := by
      have := Fin.lt_def.mp (mem_Iio.mp hi); dsimp [ilast] at this; omega
    have hmem : ilast ∈ Finset.Ioi i := mem_Ioi.mpr (mem_Iio.mp hi)
    rw [← mul_prod_erase _ _ hmem, ← mul_prod_erase _ _ hmem]
    have hrest :
        (∏ j ∈ (Finset.Ioi i).erase ilast, (((m + r j : ℕ) : K) - ((m + r i : ℕ) : K))) =
          ∏ j ∈ (Finset.Ioi i).erase ilast, (((m + j.1 : ℕ) : K) - ((m + i.1 : ℕ) : K)) := by
      refine prod_congr rfl fun j hj ↦ ?_
      have hj_ne : j.1 ≠ m - 1 := fun h ↦ (mem_erase.mp hj).1 (Fin.ext h)
      have hj_lt : j.1 < m := j.isLt
      simp [r, show i.1 + 1 ≠ m by omega, show j.1 + 1 ≠ m by omega]
    have h1 : ((m + r ilast : ℕ) : K) - ((m + r i : ℕ) : K) = ((m - i.1 : ℕ) : K) := by
      simp only [r, ilast, Nat.sub_add_cancel hm, ↓reduceIte, show i.1 + 1 ≠ m by omega,
        show m + m = (m + i.1) + (m - i.1) by omega, Nat.cast_add]; ring
    have h2 : ((m + ilast.1 : ℕ) : K) - ((m + i.1 : ℕ) : K) = ((m - 1 - i.1 : ℕ) : K) := by
      simp only [ilast, show m + (m - 1) = (m + i.1) + (m - 1 - i.1) by omega, Nat.cast_add]; ring
    rw [hrest, h1, h2]; ring
  have hprod_den : (∏ i ∈ Finset.Iio ilast, (m - 1 - i.1)) = (m - 1).factorial := by
    rw [← prod_Ico_id_eq_factorial, show (1 : ℕ) = 0 + 1 by rfl,
      ← prod_Ico_add' (fun k : ℕ ↦ k) 0 (m - 1) 1, Nat.Ico_zero_eq_range]
    refine prod_bij (fun i _ ↦ m - 2 - i.1) ?_ ?_ ?_ ?_
    · intro i hi
      have hlt : i.1 < ilast.1 := Fin.lt_def.mp (mem_Iio.mp hi)
      change i.1 < m - 1 at hlt; rw [mem_range]; omega
    · intro i₁ hi₁ i₂ hi₂ h
      have h1 : i₁.1 < ilast.1 := Fin.lt_def.mp (mem_Iio.mp hi₁)
      have h2 : i₂.1 < ilast.1 := Fin.lt_def.mp (mem_Iio.mp hi₂)
      change i₁.1 < m - 1 at h1; change i₂.1 < m - 1 at h2; exact Fin.ext (by omega)
    · intro k hk; rw [mem_range] at hk
      refine ⟨⟨m - 2 - k, by omega⟩, mem_Iio.mpr (Fin.lt_def.mpr ?_), ?_⟩
      · change m - 2 - k < m - 1; omega
      · dsimp only; omega
    · intro i hi
      have hlt : i.1 < ilast.1 := Fin.lt_def.mp (mem_Iio.mp hi)
      change i.1 < m - 1 at hlt; omega
  have hprod_num : (∏ i ∈ Finset.Iio ilast, (m - i.1)) = m.factorial := by
    have h1 : (∏ i ∈ Finset.Iio ilast, (m - i.1)) = ∏ k ∈ Ico 1 (m + 1), k := by
      rw [show Ico 1 (m + 1) = insert 1 (Ico 2 (m + 1)) by
        ext x; simp only [mem_Ico, mem_insert]; omega, prod_insert (by simp), one_mul]
      refine prod_bij (fun i _ ↦ m - i.1) ?_ ?_ ?_ ?_
      · intro i hi
        have hlt : i.1 < ilast.1 := Fin.lt_def.mp (mem_Iio.mp hi)
        change i.1 < m - 1 at hlt; rw [mem_Ico]; omega
      · intro i₁ hi₁ i₂ hi₂ h
        have h1 : i₁.1 < ilast.1 := Fin.lt_def.mp (mem_Iio.mp hi₁)
        have h2 : i₂.1 < ilast.1 := Fin.lt_def.mp (mem_Iio.mp hi₂)
        change i₁.1 < m - 1 at h1; change i₂.1 < m - 1 at h2; exact Fin.ext (by omega)
      · intro k hk; rw [mem_Ico] at hk
        refine ⟨⟨m - k, by omega⟩, mem_Iio.mpr (Fin.lt_def.mpr ?_), ?_⟩
        · change m - k < m - 1; omega
        · dsimp only; omega
      · intro _ _; rfl
    rw [h1, prod_Ico_id_eq_factorial]
  have hfac_m : (m.factorial : K) = (m : K) * ((m - 1).factorial : K) := by
    cases m with | zero => omega | succ m' => simp [Nat.factorial_succ]
  have hP_rel : P.det = (m : K) * P₀.det := by
    have h1 := congrArg (Nat.cast : ℕ → K) hprod_den
    have h2 := congrArg (Nat.cast : ℕ → K) hprod_num
    rw [Nat.cast_prod] at h1 h2; rw [h1, h2, hfac_m] at hP_ratio
    exact mul_right_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (by linear_combination hP_ratio)
  have hM_rel : M.det = (m : K) * M₀.det := by
    have hsign_ne : ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℤ) : K) ≠ 0 :=
      Int.cast_ne_zero.mpr (Units.ne_zero _)
    apply mul_left_cancel₀ hsign_ne
    calc ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℤ) : K) * M.det
        = P.det := (Matrix.det_permute' Fin.revPerm M).symm
      _ = (m : K) * P₀.det := hP_rel
      _ = (m : K) * (((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℤ) : K) * M₀.det) := by
        rw [Matrix.det_permute' Fin.revPerm M₀]
      _ = _ := by ring
  have hw_ratio : (∏ i : Fin m, w i) = (2 * (m : K)) * ∏ i : Fin m, w₀ i := by
    rw [← mul_prod_erase _ _ (mem_univ ilast), ← mul_prod_erase _ _ (mem_univ ilast)]
    have hlast : w ilast = (2 * (m : K)) * w₀ ilast := by
      simp only [w, w₀, r, ilast, Nat.sub_add_cancel hm, ↓reduceIte,
        show m + m = (m + (m - 1)) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
      push_cast [Nat.cast_sub hm]; ring
    have hrest : (∏ i ∈ univ.erase ilast, w i) = ∏ i ∈ univ.erase ilast, w₀ i := by
      refine prod_congr rfl fun i hi ↦ ?_; have := i.isLt
      simp [w, w₀, r,
        show i.1 + 1 ≠ m from fun h ↦ (mem_erase.mp hi).1 (Fin.ext (by simp [ilast]; omega))]
    rw [hlast, hrest, mul_assoc]
  have hw_ne : (∏ i : Fin m, w i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hw₀_ne : (∏ i : Fin m, w₀ i) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  apply mul_left_cancel₀ hw_ne
  rw [← Matrix.det_mul_column w H, hM_rel, Matrix.det_mul_column w₀ (invFactorialHankel K 1 m),
    hw_ratio]
  field_simp [hw₀_ne, Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm), (two_ne_zero : (2 : K) ≠ 0)]

private lemma nat_sum_choose_mul_choose_eq (n r j : ℕ) :
    ∑ k ∈ range (j + 1), n.choose (r + k + 1) * j.choose k = (n + j).choose (r + j + 1) := by
  have hext :
      ∑ k ∈ range (j + 1), n.choose (r + 1 + k) * j.choose (j - k) =
        ∑ k ∈ range (r + j + 2), n.choose k * j.choose (r + j + 1 - k) := by
    rw [← Nat.Ico_zero_eq_range,
      show ∑ k ∈ Ico 0 (j + 1), n.choose (r + 1 + k) * j.choose (j - k) =
        ∑ k ∈ Ico 0 (j + 1), n.choose (k + (r + 1)) * j.choose (r + j + 1 - (k + (r + 1))) from
        sum_congr rfl fun k _ ↦ by
          rw [show r + 1 + k = k + (r + 1) by omega,
            show r + j + 1 - (k + (r + 1)) = j - k by omega],
      sum_Ico_add' (fun t : ℕ ↦ n.choose t * j.choose (r + j + 1 - t)) 0 (j + 1) (r + 1),
      zero_add, show j + 1 + (r + 1) = r + j + 2 by omega,
      ← sum_subset (fun t ht ↦ mem_range.mpr (mem_Ico.mp ht).2)]
    intro t ht hnot; rw [mem_range] at ht; rw [mem_Ico, not_and_or] at hnot
    rw [Nat.choose_eq_zero_of_lt (by omega : j < r + j + 1 - t), mul_zero]
  calc ∑ k ∈ range (j + 1), n.choose (r + k + 1) * j.choose k
      = ∑ k ∈ range (j + 1), n.choose (r + 1 + k) * j.choose (j - k) :=
        sum_congr rfl fun k hk ↦ by
          rw [Nat.choose_symm (Nat.lt_succ_iff.mp (mem_range.mp hk)),
            show r + 1 + k = r + k + 1 by omega]
    _ = ∑ k ∈ range (r + j + 2), n.choose k * j.choose (r + j + 1 - k) := hext
    _ = (n + j).choose (r + j + 1) := by
      rw [← _root_.Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ n.choose a * j.choose b), ← Nat.add_choose_eq]

private lemma nat_descFactorial_mul_descFactorial (n r j : ℕ) :
    n.descFactorial (r + 1) * (n + j).descFactorial j =
      (1 + r + j).factorial * (n + j).choose (r + j + 1) := by
  rw [show 1 + r + j = r + j + 1 by omega]
  by_cases hrn : r + 1 ≤ n
  · have h1 : n.descFactorial (r + 1) * (n - (r + 1)).factorial = n.factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (r + 1).factorial,
        Nat.choose_mul_factorial_mul_factorial hrn]
    have h2 : (n + j).descFactorial j * n.factorial = (n + j).factorial := by
      rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm j.factorial]
      simpa [Nat.add_sub_cancel] using Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left j n)
    have h3 : (n + j).choose (r + j + 1) * (r + j + 1).factorial *
        (n - (r + 1)).factorial = (n + j).factorial := by
      rw [show n - (r + 1) = (n + j) - (r + j + 1) by omega]
      exact Nat.choose_mul_factorial_mul_factorial (by omega)
    exact Nat.mul_right_cancel (Nat.factorial_pos _) (by
      calc n.descFactorial (r + 1) * (n + j).descFactorial j * (n - (r + 1)).factorial
          = (n.descFactorial (r + 1) * (n - (r + 1)).factorial) * (n + j).descFactorial j := by ring
        _ = (n + j).descFactorial j * n.factorial := by rw [h1]; ring
        _ = (n + j).choose (r + j + 1) * (r + j + 1).factorial * (n - (r + 1)).factorial :=
          h2.trans h3.symm
        _ = _ := by ring)
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n < r + 1),
      Nat.choose_eq_zero_of_lt (by omega : n + j < r + j + 1), zero_mul, mul_zero]

/-- **Theorem `Thm.sec.3` (`\eqref{Hankel.determinants.2222}`, line 1220)**: for `1 ≤ m ≤ n`,
`(shiftedAlphaHankelMatrix n a m).det = a * (n - m) * schwarzHankelDet n a m`. -/
theorem det_shiftedAlphaHankelMatrix_eq {K : Type*} [Field K] [CharZero K]
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (a : K) :
    (shiftedAlphaHankelMatrix n a m).det =
      a * ((n : K) - (m : K)) * schwarzHankelDet n a m := by
  let r : Fin m → ℕ := fun i ↦ if i.1 + 1 = m then m else i.1
  let H : Matrix (Fin m) (Fin m) K :=
    Matrix.of fun i j : Fin m ↦ (((1 + r i + j.1).factorial : K))⁻¹
  have hmul :
      shiftedBinomHankelMatrix K n m * pascal K m =
        Matrix.diagonal (fun i : Fin m ↦ (n.descFactorial (r i + 1) : K)) *
          H * Matrix.diagonal (fun j : Fin m ↦ ((n + j.1).descFactorial j.1 : K)) := by
    ext i j; have hj_lt : j.1 < m := j.isLt
    rw [Matrix.mul_apply, Matrix.mul_assoc, Matrix.diagonal_mul, Matrix.mul_diagonal]
    simp_rw [shiftedBinomHankelMatrix, H, Matrix.of_apply, pascal_apply]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (n.choose (r i + k + 1) : K) * (j.1.choose k : K)) m,
      ← sum_subset (range_mono (by omega : j.1 + 1 ≤ m))]
    · simp_rw [← Nat.cast_mul]
      rw [← Nat.cast_sum, nat_sum_choose_mul_choose_eq]
      have hnat := congrArg (Nat.cast : ℕ → K) (nat_descFactorial_mul_descFactorial n (r i) j.1)
      push_cast at hnat
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (1 + r i + j.1))]
      rw [mul_comm, ← hnat]
    · intro k _ hknot; rw [mem_range, not_lt] at hknot
      rw [Nat.choose_eq_zero_of_lt (by omega : j.1 < k), Nat.cast_zero, mul_zero]
  have hasc1 : ∀ k : ℕ,
      (ascPochhammer K (k + 1)).eval ((n : K) - (k : K)) = (n.descFactorial (k + 1) : K) := by
    intro k; induction k with
    | zero => simp [ascPochhammer_one]
    | succ k ih =>
      rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one,
        show (n : K) - ((k + 1 : ℕ) : K) + 1 = (n : K) - (k : K) by push_cast; ring, ih]
      by_cases hkn : k + 1 ≤ n
      · rw [Nat.descFactorial_succ n (k + 1), Nat.cast_mul, Nat.cast_sub hkn]
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n < k + 1),
          Nat.descFactorial_eq_zero_iff_lt.mpr (by omega : n < k + 1 + 1)]; simp
  have hasc2 : ∀ k : ℕ,
      (ascPochhammer K k).eval ((n : K) + 1) = ((n + k).descFactorial k : K) := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
      rw [ascPochhammer_succ_right, eval_mul, ih, eval_add, eval_X, eval_natCast,
        show n + (k + 1) = (n + k) + 1 by omega, Nat.succ_descFactorial_succ, Nat.cast_mul]
      push_cast; ring
  have hdet_binom :
      (shiftedBinomHankelMatrix K n m).det =
        (2 : K)⁻¹ * ((n : K) - (m : K)) * (binomHankelMatrix K n m).det := by
    have hdet_m := congrArg Matrix.det hmul
    rw [Matrix.det_mul, det_pascal, mul_one, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_diagonal, Matrix.det_diagonal] at hdet_m
    have hdet_b := congrArg Matrix.det (binomHankelMatrix_mul_pascal_eq_diagonal_mul (K := K) n m)
    rw [Matrix.det_mul, det_pascal, mul_one, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_diagonal, Matrix.det_diagonal] at hdet_b
    have hH : H.det = (2 : K)⁻¹ * (invFactorialHankel K 1 m).det :=
      det_shiftedInvFactorialHankel hm
    have hprod_r :
        (∏ i : Fin m, (n.descFactorial (r i + 1) : K)) =
          ((n : K) - (m : K)) * ∏ i : Fin m, (ascPochhammer K (i.1 + 1)).eval ((n : K) - i.1) := by
      let ilast : Fin m := ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
      rw [← mul_prod_erase _ _ (mem_univ ilast), ← mul_prod_erase _ _ (mem_univ ilast)]
      have hlast : (n.descFactorial (r ilast + 1) : K) =
          ((n : K) - (m : K)) * (ascPochhammer K (ilast.1 + 1)).eval ((n : K) - ilast.1) := by
        simp only [r, ilast, Nat.sub_add_cancel hm, ↓reduceIte]
        have hm_eq : m = (m - 1) + 1 := (Nat.sub_add_cancel hm).symm
        conv_rhs => rw [hm_eq, Nat.add_sub_cancel]
        rw [hasc1 (m - 1), ← hm_eq, Nat.descFactorial_succ n m, Nat.cast_mul, Nat.cast_sub hmn]
      have hrest :
          (∏ i ∈ univ.erase ilast, (n.descFactorial (r i + 1) : K)) =
            ∏ i ∈ univ.erase ilast, (ascPochhammer K (i.1 + 1)).eval ((n : K) - i.1) := by
        refine prod_congr rfl fun i hi ↦ ?_
        have hi_ne : i.1 ≠ m - 1 := fun h ↦ (mem_erase.mp hi).1 (Fin.ext h)
        have := i.isLt
        simp [r, show i.1 + 1 ≠ m by omega, hasc1]
      rw [hlast, hrest, mul_assoc]
    have hprod_j :
        (∏ j : Fin m, ((n + j.1).descFactorial j.1 : K)) =
          ∏ j : Fin m, (ascPochhammer K j.1).eval ((n : K) + 1) :=
      prod_congr rfl fun j _ ↦ (hasc2 j.1).symm
    rw [hdet_m, hprod_r, hH, hprod_j, hdet_b]; ring
  rw [det_shiftedAlphaHankelMatrix_eq_binom n a hm, hdet_binom, det_binomHankelMatrix hm hmn,
    schwarzHankelDet_eq hm hmn a, pow_add (2 : K), pow_one, pow_succ a (m ^ 2)]
  have hsign : (m + m * (m - 1) / 2) * 2 = m * (m + 1) := by
    have h1 := Nat.mul_div_cancel' (Nat.even_mul_pred_self m).two_dvd
    have h1' : m * (m - 1) / 2 * 2 = m * (m - 1) := by linarith [h1]
    have hlhs : (m + m * (m - 1) / 2) * 2 = m * 2 + m * (m - 1) / 2 * 2 := Nat.add_mul m _ 2
    rw [hlhs, h1']
    cases m with | zero => simp | succ m' => simp only [Nat.add_sub_cancel]; ring
  have hp : (-1 : K) ^ m * (-1 : K) ^ (m * (m - 1) / 2) = (-1 : K) ^ (m * (m + 1) / 2) := by
    rw [← pow_add, Nat.eq_div_of_mul_eq_left two_ne_zero hsign]
  calc (-1 : K) ^ m * ((2 : K) ^ (m * (m - 1)) * 2) * (a ^ (m ^ 2) * a) *
          ((2 : K)⁻¹ * ((n : K) - (m : K)) *
            ((-1 : K) ^ (m * (m - 1) / 2) * (n.choose m : K) *
              ∏ k ∈ range m, ((n + k).choose (n - k) : K) / ((m + k).choose (m - k) : K)))
      = ((2 : K) * (2 : K)⁻¹) * a * ((n : K) - (m : K)) *
          (((-1 : K) ^ m * (-1 : K) ^ (m * (m - 1) / 2)) * a ^ (m ^ 2) *
            (2 : K) ^ (m * (m - 1)) * (n.choose m : K) *
            ∏ k ∈ range m, ((n + k).choose (n - k) : K) / ((m + k).choose (m - k) : K)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (by norm_num), one_mul, hp]

/-- **Exact shifted Hankel minor (`D'_m(R) = a n D_m(R)`, line 1254)**: for `1 ≤ m ≤ n`,
`shiftedSchwarzHankelDet n a m = a * (n : K) * schwarzHankelDet n a m`. -/
theorem shiftedSchwarzHankelDet_eq {K : Type*} [Field K] [CharZero K]
    {n m : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) (a : K) :
    shiftedSchwarzHankelDet n a m = a * (n : K) * schwarzHankelDet n a m := by
  rw [shiftedSchwarzHankelDet_eq_det_shiftedAlphaHankelMatrix_add n a hm,
    det_shiftedAlphaHankelMatrix_eq hm hmn a]
  ring

end ShiftedHankel

end

end Papers.arxiv_2406_11032
