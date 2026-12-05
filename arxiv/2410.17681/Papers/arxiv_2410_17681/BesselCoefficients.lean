module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryan L. Acosta Babb, "A partial converse to
   the Riemann--Lebesgue lemma for Bessel--Fourier series of order zero", arXiv:2410.17681 (v1),
   https://arxiv.org/abs/2410.17681. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.RadonTransform.BesselZero

/-!
# Order-Zero Bessel--Fourier Coefficients and Lommel Orthogonality

Formalization of the order-zero Bessel--Fourier coefficient foundations (`intro.tex`, lines
55--60) and Section 2 derivative, primitive, and Lommel orthogonality results (`bg.tex`,
`conc.tex`) of Acosta Babb, *A partial converse to the Riemann--Lebesgue lemma for Bessel--Fourier
series of order zero* (`arXiv:2410.17681v1`).

1. **Bessel--Fourier coefficients**: `Papers.arxiv_2410_17681.besselFourierCoeff`, linearity,
   scalar multiplication, weighted integrability, and the weighted `L^1([0, 1], x dx)` coefficient
   bound.
2. **Derivative, primitive, and Lommel orthogonality**:
   `Papers.arxiv_2410_17681.deriv_besselJ_zero_eq`, nonvanishing
   `Papers.arxiv_2410_17681.besselJ_one_besselJZero_ne_zero`, the primitive formulas on
   `[0, j_m]` and `[0, 1]`, Lommel `L^2([0, 1], x dx)` orthogonality and normalization, and the
   Kronecker-delta evaluation `Papers.arxiv_2410_17681.besselFourierCoeff_besselJ_zero`.

## Main declarations

* `Papers.arxiv_2410_17681.besselFourierCoeff`,
  `Papers.arxiv_2410_17681.besselFourierCoeff_def`,
  `Papers.arxiv_2410_17681.besselFourierCoeff_zero`,
  `Papers.arxiv_2410_17681.besselFourierCoeff_zero_fun`,
  `Papers.arxiv_2410_17681.intervalIntegrable_besselFourier`,
  `Papers.arxiv_2410_17681.besselFourierCoeff_neg`,
  `Papers.arxiv_2410_17681.besselFourierCoeff_const_mul`,
  `Papers.arxiv_2410_17681.besselFourierCoeff_smul`,
  `Papers.arxiv_2410_17681.besselFourierCoeff_add`,
  `Papers.arxiv_2410_17681.besselFourierCoeff_sub`,
  `Papers.arxiv_2410_17681.besselFourierCoeff_sum`,
  `Papers.arxiv_2410_17681.abs_besselFourierCoeff_le`.
* `Papers.arxiv_2410_17681.deriv_besselJ_zero_eq`,
  `Papers.arxiv_2410_17681.besselJ_one_besselJZero_ne_zero`,
  `Papers.arxiv_2410_17681.integral_mul_besselJ_zero_eq`,
  `Papers.arxiv_2410_17681.integral_mul_besselJ_zero_unit`,
  `Papers.arxiv_2410_17681.integral_besselJ_zero_mul_besselJ_zero_eq_zero`,
  `Papers.arxiv_2410_17681.integral_besselJ_zero_sq_mul`,
  `Papers.arxiv_2410_17681.besselFourierCoeff_besselJ_zero`.

## Source correspondence

* `intro.tex` (lines 55--60):
  `Papers.arxiv_2410_17681.besselFourierCoeff*`.
* `bg.tex`:
  - `\label{eqn:J0prime}`: `Papers.arxiv_2410_17681.deriv_besselJ_zero_eq`.
  - `\label{eqn:intJ0rdr}`: `Papers.arxiv_2410_17681.integral_mul_besselJ_zero_eq`,
    `Papers.arxiv_2410_17681.integral_mul_besselJ_zero_unit`.
* `conc.tex` (Lommel orthogonality & normalization):
  `Papers.arxiv_2410_17681.integral_besselJ_zero_mul_besselJ_zero_eq_zero`,
  `Papers.arxiv_2410_17681.integral_besselJ_zero_sq_mul`,
  `Papers.arxiv_2410_17681.besselFourierCoeff_besselJ_zero`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set MeasureTheory Real
open scoped Topology Real

namespace Papers.arxiv_2410_17681

/-! ### Bessel--Fourier coefficients and weighted `L^1` properties -/

/-- Order-zero Bessel--Fourier coefficient `f_m = (2 / J_1(j_m)^2) ∫_0^1 f(x) J_0(j_m x) x dx`
of a real-valued function `f` on `[0, 1]` for `m ≥ 1` (`0` at the dummy index `m = 0`). -/
def besselFourierCoeff (f : ℝ → ℝ) (m : ℕ) : ℝ :=
  2 / besselJ 1 (besselJZero m) ^ 2 *
    ∫ x in (0 : ℝ)..1, f x * besselJ 0 (besselJZero m * x) * x

/-- Unfolding formula for `Papers.arxiv_2410_17681.besselFourierCoeff`. -/
lemma besselFourierCoeff_def (f : ℝ → ℝ) (m : ℕ) :
    besselFourierCoeff f m =
      2 / besselJ 1 (besselJZero m) ^ 2 *
        ∫ x in (0 : ℝ)..1, f x * besselJ 0 (besselJZero m * x) * x := by
  rfl

@[simp, grind =]
theorem besselFourierCoeff_zero (f : ℝ → ℝ) : besselFourierCoeff f 0 = 0 := by
  simp [besselFourierCoeff_def, besselJZero_zero]

@[simp, grind =]
theorem besselFourierCoeff_zero_fun (m : ℕ) : besselFourierCoeff (fun _ ↦ 0) m = 0 := by
  simp [besselFourierCoeff_def]

/-- Weighted integrability of `x ↦ f x * x` on `[0, 1]` implies interval integrability of the
Bessel--Fourier integrand `x ↦ f x * J_0(j_m x) * x`. -/
theorem intervalIntegrable_besselFourier {f : ℝ → ℝ}
    (hf : IntervalIntegrable (fun x ↦ f x * x) volume 0 1) (m : ℕ) :
    IntervalIntegrable (fun x ↦ f x * besselJ 0 (besselJZero m * x) * x) volume 0 1 := by
  have hcont : ContinuousOn (fun x : ℝ ↦ besselJ 0 (besselJZero m * x)) (uIcc 0 1) := by
    have h0 : Continuous (besselJ 0) := by simpa using continuous_besselJ_natCast 0
    exact (h0.comp (continuous_const.mul continuous_id)).continuousOn
  exact (hf.mul_continuousOn hcont).congr fun x _ ↦ by ring

/-- Negation property of `Papers.arxiv_2410_17681.besselFourierCoeff`. -/
theorem besselFourierCoeff_neg (f : ℝ → ℝ) (m : ℕ) :
    besselFourierCoeff (fun x ↦ -f x) m = -besselFourierCoeff f m := by
  rw [besselFourierCoeff_def, besselFourierCoeff_def]
  have heq : (fun x ↦ -f x * besselJ 0 (besselJZero m * x) * x) =
      fun x ↦ -(f x * besselJ 0 (besselJZero m * x) * x) := by ext x; ring
  rw [heq, intervalIntegral.integral_neg, mul_neg]

/-- Scalar multiplication property of `Papers.arxiv_2410_17681.besselFourierCoeff`. -/
theorem besselFourierCoeff_const_mul (c : ℝ) (f : ℝ → ℝ) (m : ℕ) :
    besselFourierCoeff (fun x ↦ c * f x) m = c * besselFourierCoeff f m := by
  rw [besselFourierCoeff_def, besselFourierCoeff_def]
  have heq : (fun x ↦ c * f x * besselJ 0 (besselJZero m * x) * x) =
      fun x ↦ c * (f x * besselJ 0 (besselJZero m * x) * x) := by ext x; ring
  rw [heq, intervalIntegral.integral_const_mul]; ring

/-- Pointwise scalar action property of `Papers.arxiv_2410_17681.besselFourierCoeff`. -/
theorem besselFourierCoeff_smul (c : ℝ) (f : ℝ → ℝ) (m : ℕ) :
    besselFourierCoeff (c • f) m = c * besselFourierCoeff f m :=
  besselFourierCoeff_const_mul c f m

/-- Additivity of `Papers.arxiv_2410_17681.besselFourierCoeff` on `L^1([0, 1], x dx)`. -/
theorem besselFourierCoeff_add {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun x ↦ f x * x) volume 0 1)
    (hg : IntervalIntegrable (fun x ↦ g x * x) volume 0 1) (m : ℕ) :
    besselFourierCoeff (fun x ↦ f x + g x) m =
      besselFourierCoeff f m + besselFourierCoeff g m := by
  rw [besselFourierCoeff_def, besselFourierCoeff_def, besselFourierCoeff_def]
  have heq : (fun x ↦ (f x + g x) * besselJ 0 (besselJZero m * x) * x) =
      fun x ↦ f x * besselJ 0 (besselJZero m * x) * x +
        g x * besselJ 0 (besselJZero m * x) * x := by ext x; ring
  rw [heq, intervalIntegral.integral_add
    (intervalIntegrable_besselFourier hf m) (intervalIntegrable_besselFourier hg m), mul_add]

/-- Subtraction property of `Papers.arxiv_2410_17681.besselFourierCoeff` on
`L^1([0, 1], x dx)`. -/
theorem besselFourierCoeff_sub {f g : ℝ → ℝ}
    (hf : IntervalIntegrable (fun x ↦ f x * x) volume 0 1)
    (hg : IntervalIntegrable (fun x ↦ g x * x) volume 0 1) (m : ℕ) :
    besselFourierCoeff (fun x ↦ f x - g x) m =
      besselFourierCoeff f m - besselFourierCoeff g m := by
  have heq : (fun x ↦ f x - g x) = fun x ↦ f x + -g x := by ext x; ring
  have hg_neg : IntervalIntegrable (fun x ↦ -g x * x) volume 0 1 :=
    hg.neg.congr fun x _ ↦ by dsimp only [Pi.neg_apply]; ring
  rw [heq, besselFourierCoeff_add hf hg_neg, besselFourierCoeff_neg]; ring

/-- Finite-sum linearity of `Papers.arxiv_2410_17681.besselFourierCoeff` on
`L^1([0, 1], x dx)`. -/
theorem besselFourierCoeff_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ → ℝ)
    (hf : ∀ i ∈ s, IntervalIntegrable (fun x ↦ f i x * x) volume 0 1) (m : ℕ) :
    besselFourierCoeff (fun x ↦ ∑ i ∈ s, f i x) m =
      ∑ i ∈ s, besselFourierCoeff (f i) m := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    have hfa : IntervalIntegrable (fun x ↦ f a x * x) volume 0 1 :=
      hf a (Finset.mem_insert_self a s)
    have hfs : IntervalIntegrable (fun x ↦ (∑ i ∈ s, f i x) * x) volume 0 1 := by
      refine (IntervalIntegrable.sum s fun i hi ↦
        hf i (Finset.mem_insert_of_mem hi)).congr fun x _ ↦ ?_
      rw [Finset.sum_apply, Finset.sum_mul]
    have hfun : (fun x ↦ ∑ i ∈ insert a s, f i x) = fun x ↦ f a x + ∑ i ∈ s, f i x := by
      ext x; rw [Finset.sum_insert ha]
    rw [hfun, besselFourierCoeff_add hfa hfs, Finset.sum_insert ha,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-- Weighted `L^1([0, 1], x dx)` bound on `Papers.arxiv_2410_17681.besselFourierCoeff`:
`|f_m| ≤ (2 / J_1(j_m)^2) ∫_0^1 |f(x)| x dx`. -/
theorem abs_besselFourierCoeff_le {f : ℝ → ℝ}
    (hf : IntervalIntegrable (fun x ↦ f x * x) volume 0 1) (m : ℕ) :
    |besselFourierCoeff f m| ≤
      2 / besselJ 1 (besselJZero m) ^ 2 * ∫ x in (0 : ℝ)..1, |f x| * x := by
  have hpref : 0 ≤ 2 / besselJ 1 (besselJZero m) ^ 2 := by positivity
  rw [besselFourierCoeff_def, abs_mul, abs_of_nonneg hpref]
  refine mul_le_mul_of_nonneg_left ?_ hpref
  have h1 : |∫ x in (0 : ℝ)..1, f x * besselJ 0 (besselJZero m * x) * x| ≤
      ∫ x in (0 : ℝ)..1, |f x * besselJ 0 (besselJZero m * x) * x| :=
    intervalIntegral.abs_integral_le_integral_abs zero_le_one
  have habs_int : IntervalIntegrable (fun x ↦ |f x| * x) volume 0 1 := by
    refine hf.abs.congr fun x hx ↦ ?_
    rw [uIoc_of_le zero_le_one] at hx
    rw [abs_mul, abs_of_pos hx.1]
  have h2 : (∫ x in (0 : ℝ)..1, |f x * besselJ 0 (besselJZero m * x) * x|) ≤
      ∫ x in (0 : ℝ)..1, |f x| * x := by
    refine intervalIntegral.integral_mono_on zero_le_one
      (intervalIntegrable_besselFourier hf m).abs habs_int fun x hx ↦ ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hx.1]
    have hJ : |besselJ 0 (besselJZero m * x)| ≤ 1 := by
      simpa using abs_besselJ_natCast_le_one 0 (besselJZero m * x)
    calc |f x| * |besselJ 0 (besselJZero m * x)| * x
        ≤ |f x| * 1 * x := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hJ (abs_nonneg _)) hx.1
      _ = |f x| * x := by ring
  exact h1.trans h2

/-! ### Derivative, primitive, and Lommel orthogonality / normalization -/

/-- Derivative formula `J_0'(x) = -J_1(x)` for all `x : ℝ`. -/
theorem deriv_besselJ_zero_eq (x : ℝ) : deriv (besselJ 0) x = -besselJ 1 x :=
  deriv_besselJ_zero x

/-- For `m ≥ 1`, `J_1(j_m) ≠ 0` since `j_m > 0` is a simple zero of `J_0` and `J_0' = -J_1`. -/
theorem besselJ_one_besselJZero_ne_zero {m : ℕ} (hm : 1 ≤ m) :
    besselJ 1 (besselJZero m) ≠ 0 := by
  have hne := deriv_besselJ_zero_ne_zero_of_eq_zero (besselJZero_pos hm) (besselJ_besselJZero hm)
  rw [deriv_besselJ_zero_eq, neg_ne_zero] at hne
  exact hne

/-- Primitive formula `\int_0^{j_m} J_0(y) y dy = j_m J_1(j_m)` for `1 ≤ m`. -/
theorem integral_mul_besselJ_zero_eq {m : ℕ} (_hm : 1 ≤ m) :
    ∫ y in (0 : ℝ)..(besselJZero m), besselJ 0 y * y =
      besselJZero m * besselJ 1 (besselJZero m) := by
  have hderiv : ∀ y ∈ uIcc (0 : ℝ) (besselJZero m),
      HasDerivAt (fun t ↦ t * besselJ 1 t) (besselJ 0 y * y) y := fun y _ ↦
    (hasDerivAt_mul_besselJ_one y).congr_deriv (mul_comm _ _)
  have h0 : Continuous (besselJ 0) := by simpa using continuous_besselJ_natCast 0
  have hcont : Continuous (fun y : ℝ ↦ besselJ 0 y * y) := h0.mul continuous_id
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable _ _)

/-- Rescaled primitive on `[0, 1]`: for `1 ≤ m`,
`\int_0^1 J_0(j_m x) x dx = J_1(j_m) / j_m`. -/
theorem integral_mul_besselJ_zero_unit {m : ℕ} (hm : 1 ≤ m) :
    ∫ x in (0 : ℝ)..1, besselJ 0 (besselJZero m * x) * x =
      besselJ 1 (besselJZero m) / besselJZero m := by
  have hj : besselJZero m ≠ 0 := (besselJZero_pos hm).ne'
  have hsub := intervalIntegral.integral_comp_mul_left (f := fun y : ℝ ↦ besselJ 0 y * y)
    (a := (0 : ℝ)) (b := 1) hj
  rw [mul_zero, mul_one, smul_eq_mul, integral_mul_besselJ_zero_eq hm] at hsub
  have hscale : ∫ x in (0 : ℝ)..1, besselJ 0 (besselJZero m * x) * (besselJZero m * x) =
      besselJZero m * ∫ x in (0 : ℝ)..1, besselJ 0 (besselJZero m * x) * x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦ by ring
  rw [hscale, inv_mul_cancel_left₀ hj] at hsub
  exact eq_div_of_mul_eq hj (by linarith)

private lemma hasDerivAt_besselJ_zero_mul (c x : ℝ) :
    HasDerivAt (fun t ↦ besselJ 0 (c * t)) (c * deriv (besselJ 0) (c * x)) x :=
  (((by simpa using (analyticAt_besselJ_natCast 0 (c * x)).differentiableAt :
    DifferentiableAt ℝ (besselJ 0) (c * x)).hasDerivAt.comp x
    (by simpa using (hasDerivAt_id' x).const_mul c))).congr_deriv (mul_comm _ _)

private lemma hasDerivAt_deriv_besselJ_zero_mul (c x : ℝ) :
    HasDerivAt (fun t ↦ deriv (besselJ 0) (c * t)) (c * deriv (deriv (besselJ 0)) (c * x)) x :=
  (((by simpa using (analyticAt_besselJ_natCast 0 (c * x)).deriv.differentiableAt :
    DifferentiableAt ℝ (deriv (besselJ 0)) (c * x)).hasDerivAt.comp x
    (by simpa using (hasDerivAt_id' x).const_mul c))).congr_deriv (mul_comm _ _)

/-- **Lommel orthogonality** of `{x ↦ J_0(j_m x)}` on `[0, 1]` with weight `x dx`: for `1 ≤ k`,
`1 ≤ m`, and `k ≠ m`, `\int_0^1 J_0(j_k x) J_0(j_m x) x dx = 0`. -/
theorem integral_besselJ_zero_mul_besselJ_zero_eq_zero {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    (hkm : k ≠ m) :
    ∫ x in (0 : ℝ)..1, besselJ 0 (besselJZero k * x) * besselJ 0 (besselJZero m * x) * x =
      0 := by
  set α : ℝ := besselJZero k
  set β : ℝ := besselJZero m
  have hden : β ^ 2 - α ^ 2 ≠ 0 := fun h0 ↦
    (sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : α ^ 2 = β ^ 2)).elim
      (strictMono_besselJZero.injective.ne hkm)
      fun h ↦ by linarith [besselJZero_pos hk, besselJZero_pos hm]
  have hasD : ∀ c x : ℝ, HasDerivAt (fun t ↦ t * (c * deriv (besselJ 0) (c * t)))
      (-(c ^ 2 * (x * besselJ 0 (c * x)))) x := fun c x ↦ by
    refine ((hasDerivAt_id' x).fun_mul
      ((hasDerivAt_deriv_besselJ_zero_mul c x).const_mul c)).congr_deriv ?_
    linear_combination c * besselJ_zero_ode (c * x)
  let F : ℝ → ℝ := fun x ↦
    x * (α * deriv (besselJ 0) (α * x)) * besselJ 0 (β * x) -
      x * (β * deriv (besselJ 0) (β * x)) * besselJ 0 (α * x)
  have hF_deriv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F ((β ^ 2 - α ^ 2) * (besselJ 0 (α * x) * besselJ 0 (β * x) * x)) x :=
    fun x _ ↦
      (((hasD α x).fun_mul (hasDerivAt_besselJ_zero_mul β x)).fun_sub
        ((hasD β x).fun_mul (hasDerivAt_besselJ_zero_mul α x))).congr_deriv (by ring)
  have h0 : Continuous (besselJ 0) := by simpa using continuous_besselJ_natCast 0
  have hcont : Continuous (fun x : ℝ ↦
      (β ^ 2 - α ^ 2) * (besselJ 0 (α * x) * besselJ 0 (β * x) * x)) :=
    continuous_const.mul (((h0.comp (continuous_const.mul continuous_id)).mul
      (h0.comp (continuous_const.mul continuous_id))).mul continuous_id)
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hcont.intervalIntegrable 0 1)
  have hF1 : F 1 = 0 := by
    dsimp only [F]; rw [mul_one, mul_one, besselJ_besselJZero hk, besselJ_besselJZero hm]; ring
  rw [hF1, show F 0 = 0 by simp [F], sub_zero, intervalIntegral.integral_const_mul] at hftc
  exact (mul_eq_zero.mp hftc).resolve_left hden

/-- **Lommel normalization** on `[0, 1]` with weight `x dx`: for `1 ≤ m`,
`\int_0^1 J_0(j_m x)^2 x dx = J_1(j_m)^2 / 2`. -/
theorem integral_besselJ_zero_sq_mul {m : ℕ} (hm : 1 ≤ m) :
    ∫ x in (0 : ℝ)..1, besselJ 0 (besselJZero m * x) ^ 2 * x =
      besselJ 1 (besselJZero m) ^ 2 / 2 := by
  set α : ℝ := besselJZero m
  let F : ℝ → ℝ := fun x ↦
    (1 / 2) * (x ^ 2 * deriv (besselJ 0) (α * x) ^ 2 + x ^ 2 * besselJ 0 (α * x) ^ 2)
  have hF_deriv : ∀ x ∈ uIcc (0 : ℝ) 1,
      HasDerivAt F (besselJ 0 (α * x) ^ 2 * x) x := fun x _ ↦ by
    have h1 : HasDerivAt (fun t ↦ deriv (besselJ 0) (α * t) ^ 2)
        (2 * deriv (besselJ 0) (α * x) * (α * deriv (deriv (besselJ 0)) (α * x))) x :=
      ((hasDerivAt_deriv_besselJ_zero_mul α x).pow 2).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t ↦ besselJ 0 (α * t) ^ 2)
        (2 * besselJ 0 (α * x) * (α * deriv (besselJ 0) (α * x))) x :=
      ((hasDerivAt_besselJ_zero_mul α x).pow 2).congr_deriv (by ring)
    have hx2 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x := by simpa using hasDerivAt_pow 2 x
    refine ((((hx2.fun_mul h1).fun_add (hx2.fun_mul h2)).const_mul (1 / 2))).congr_deriv ?_
    linear_combination x * deriv (besselJ 0) (α * x) * besselJ_zero_ode (α * x)
  have h0 : Continuous (besselJ 0) := by simpa using continuous_besselJ_natCast 0
  have hcont : Continuous (fun x : ℝ ↦ besselJ 0 (α * x) ^ 2 * x) :=
    ((h0.comp (continuous_const.mul continuous_id)).pow 2).mul continuous_id
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv
    (hcont.intervalIntegrable 0 1)
  have hF1 : F 1 = besselJ 1 α ^ 2 / 2 := by
    dsimp only [F]
    rw [one_pow, one_mul, one_mul, mul_one, besselJ_besselJZero hm, deriv_besselJ_zero_eq]; ring
  rw [hftc, hF1, show F 0 = 0 by simp [F], sub_zero]

/-- Orthogonality of Bessel--Fourier coefficients on the basis functions `J_0(j_k x)`: for `1 ≤ k`
and `1 ≤ m`, `(J_0(j_k ·))_m = if k = m then 1 else 0`. -/
theorem besselFourierCoeff_besselJ_zero {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    besselFourierCoeff (fun x ↦ besselJ 0 (besselJZero k * x)) m = if k = m then 1 else 0 := by
  rw [besselFourierCoeff_def]
  split_ifs with hkm
  · subst hkm
    have heq : (fun x : ℝ ↦ besselJ 0 (besselJZero k * x) * besselJ 0 (besselJZero k * x) * x) =
        fun x : ℝ ↦ besselJ 0 (besselJZero k * x) ^ 2 * x := by ext x; ring
    rw [heq, integral_besselJ_zero_sq_mul hk]
    have hJ1 : besselJ 1 (besselJZero k) ≠ 0 := besselJ_one_besselJZero_ne_zero hk
    field_simp [hJ1]
  · rw [integral_besselJ_zero_mul_besselJ_zero_eq_zero hk hm hkm, mul_zero]

end Papers.arxiv_2410_17681
