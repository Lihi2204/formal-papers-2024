module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Dwivedi, Vivek Sahai, "On the discrete
   analogues of Appell function $F_3$", arXiv:2401.07509, https://arxiv.org/abs/2401.07509.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Papers.arxiv_2401_07509.Foundations

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Difference and Differential Operators, Integral Kernels, and Finite-Sum Calculus

This module defines the difference operators `Δ`, `ρ`, and `Θ = t · ρ · Δ`, and the Euler
differential operator `θ = x · d/dx` used throughout Dwivedi and Sahai (`arXiv:2401.07509`,
2024-01-15), and establishes their fundamental algebraic and analytic properties:

1. **Difference operators**: `deltaOp` (`Δ f t = f (t + 1) - f t`), `rhoOp` (`ρ f t = f (t - 1)`),
   `thetaDiffOp` (`Θ f t = t * (f t - f (t - 1))`), their linearity, composition, and exact action
   on the discrete monomial `(-1)^{n k} (-t)_{n k}` (eq. (2.9) and Section 3).
2. **Differential operators**: `eulerOp` (`θ f x = x * deriv f x`), `iteratedDeriv` on power
   functions `x ^ (a + m)` on `Complex.slitPlane`, and termwise `r`-fold differentiation of
   polynomials and finite double sums.
3. **Integral kernels**: the 2D simplex Beta integral on `{(u, v) : 0 < u, 0 < v, u + v < 1}`
   evaluating `∫∫ u^{b₁+m-1} v^{b₂+n-1} (1-u-v)^{c-b₁-b₂-1} = Γ(b₁+m) Γ(b₂+n) Γ(c-b₁-b₂) /
   Γ(c+m+n)`, and Euler's Gamma integral `∫₀^∞ e^{-u} u^{a+m-1} du = Γ(a+m)` for `0 < a.re`.

## Main declarations (in `namespace Papers.arxiv_2401_07509`)

* `deltaOp`, `rhoOp`, `thetaDiffOp`, `eulerOp`: difference and Euler differential operators with
  `_def`, `_apply`, linearity, and monomial action lemmas.
* `thetaDiffOp_neg_one_pow_poch`: `Θ_t ((-1)^{n k} (-t)_{n k}) = n k (-1)^{n k} (-t)_{n k}`
  (eq. (2.9)).
* `deltaOp_neg_one_pow_poch`: `Δ_t ((-1)^k (-t)_k) = k (-1)^{k-1} (-t)_{k-1}` (Section 3).
* `iteratedDeriv_cpow_slitPlane`: `r`-th derivative of `x ↦ x ^ α` on `Complex.slitPlane`.
* `simplex2D`, `simplexBeta_eq_gamma`, `simplexBeta_poch_ratio`: 2D simplex Beta integral
  (eq. (2.20)).
* `gammaIntegral_add_nat`: Gamma integral evaluation for
  `∫_{Ioi 0} e^{-u} u^{a + m - 1} du = Γ(a) * (a)_m` (eq. (2.22)).

## Source correspondence

* `main.tex` (`arXiv:2401.07509`, 2024-01-15):
  - Section 2.1, eq. (2.9): `deltaOp`, `rhoOp`, `thetaDiffOp`, `thetaDiffOp_neg_one_pow_poch`.
  - Section 2.2, eqs. (2.20), (2.22): `simplex2D`, `simplexBeta_eq_gamma`,
    `simplexBeta_poch_ratio`, `gammaIntegral_add_nat`.
  - Section 3, opening paragraph: `deltaOp_neg_one_pow_poch`, `eulerOp`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped Nat BigOperators Topology
open Filter Finset MeasureTheory Set

namespace Papers.arxiv_2401_07509

/-! ### 1. Difference Operators `Δ`, `ρ`, `Θ` -/

/-- Forward difference operator `(Δ f)(t) = f(t + 1) - f(t)`. -/
def deltaOp (f : ℂ → ℂ) (t : ℂ) : ℂ :=
  f (t + 1) - f t

theorem deltaOp_def (f : ℂ → ℂ) : deltaOp f = fun t ↦ f (t + 1) - f t := rfl

@[simp, grind =]
theorem deltaOp_apply (f : ℂ → ℂ) (t : ℂ) : deltaOp f t = f (t + 1) - f t := rfl

/-- Backward shift operator `(ρ f)(t) = f(t - 1)`. -/
def rhoOp (f : ℂ → ℂ) (t : ℂ) : ℂ :=
  f (t - 1)

theorem rhoOp_def (f : ℂ → ℂ) : rhoOp f = fun t ↦ f (t - 1) := rfl

@[simp, grind =]
theorem rhoOp_apply (f : ℂ → ℂ) (t : ℂ) : rhoOp f t = f (t - 1) := rfl

theorem rhoOp_iter (f : ℂ → ℂ) (k : ℕ) (t : ℂ) : (rhoOp^[k] f) t = f (t - k) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', rhoOp_apply, ih]
    congr 1; push_cast; ring

/-- The discrete Euler difference operator `Θ = t · ρ · Δ`, explicitly
`(Θ f)(t) = t * (f(t) - f(t - 1))`. -/
def thetaDiffOp (f : ℂ → ℂ) (t : ℂ) : ℂ :=
  t * rhoOp (deltaOp f) t

theorem thetaDiffOp_def (f : ℂ → ℂ) :
    thetaDiffOp f = fun t ↦ t * rhoOp (deltaOp f) t := rfl

@[simp, grind =]
theorem thetaDiffOp_apply (f : ℂ → ℂ) (t : ℂ) :
    thetaDiffOp f t = t * (f t - f (t - 1)) := by
  simp [thetaDiffOp, rhoOp, deltaOp]

theorem deltaOp_add (f g : ℂ → ℂ) (t : ℂ) :
    deltaOp (fun u ↦ f u + g u) t = deltaOp f t + deltaOp g t := by
  simp [deltaOp]; ring

theorem deltaOp_const_mul (c : ℂ) (f : ℂ → ℂ) (t : ℂ) :
    deltaOp (fun u ↦ c * f u) t = c * deltaOp f t := by
  simp [deltaOp]; ring

theorem deltaOp_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (t : ℂ) :
    deltaOp (fun u ↦ ∑ i ∈ s, f i u) t = ∑ i ∈ s, deltaOp (f i) t := by
  simp [deltaOp, Finset.sum_sub_distrib]

theorem deltaOp_iter_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (r : ℕ) (t : ℂ) :
    (deltaOp^[r] (fun u ↦ ∑ i ∈ s, f i u)) t = ∑ i ∈ s, (deltaOp^[r] (f i)) t := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', deltaOp_apply, ih, ih]
    simp only [Function.iterate_succ_apply', deltaOp_apply, Finset.sum_sub_distrib]

theorem deltaOp_iter_const_mul (c : ℂ) (f : ℂ → ℂ) (r : ℕ) (t : ℂ) :
    (deltaOp^[r] (fun u ↦ c * f u)) t = c * (deltaOp^[r] f) t := by
  induction r generalizing t with
  | zero => simp
  | succ r ih =>
    rw [Function.iterate_succ_apply', deltaOp_apply, ih, ih]
    simp only [Function.iterate_succ_apply', deltaOp_apply]
    ring

theorem thetaDiffOp_add (f g : ℂ → ℂ) (t : ℂ) :
    thetaDiffOp (fun u ↦ f u + g u) t = thetaDiffOp f t + thetaDiffOp g t := by
  simp [thetaDiffOp_apply]; ring

theorem thetaDiffOp_const_mul (c : ℂ) (f : ℂ → ℂ) (t : ℂ) :
    thetaDiffOp (fun u ↦ c * f u) t = c * thetaDiffOp f t := by
  simp [thetaDiffOp_apply]; ring

theorem thetaDiffOp_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (t : ℂ) :
    thetaDiffOp (fun u ↦ ∑ i ∈ s, f i u) t = ∑ i ∈ s, thetaDiffOp (f i) t := by
  simp only [thetaDiffOp_apply]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum]

/-- Forward difference of `(-1)^m (-t)_m`:
`Δ_t ((-1)^m (-t)_m) = m * (-1)^{m-1} * (-t)_{m-1}` for `m ≥ 1` (and `0` for `m = 0`). -/
theorem deltaOp_neg_one_pow_poch (m : ℕ) (t : ℂ) :
    deltaOp (fun u ↦ (-1 : ℂ) ^ m * poch (-u) m) t =
      if m = 0 then 0 else (m : ℂ) * (-1 : ℂ) ^ (m - 1) * poch (-t) (m - 1) := by
  cases m with
  | zero => simp [deltaOp]
  | succ m =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
      deltaOp_apply]
    have h1 : poch (-(t + 1)) (m + 1) = (-(t + 1)) * poch (-t) m := by
      rw [poch_succ_left]
      congr 2
      ring
    have h2 : poch (-t) (m + 1) = poch (-t) m * (-t + m) := poch_succ_right (-t) m
    rw [h1, h2, pow_succ]
    push_cast
    ring

/-- Action of `Θ_t` on `(-1)^m (-t)_m`: `Θ_t ((-1)^m (-t)_m) = m * (-1)^m * (-t)_m`. -/
theorem thetaDiffOp_neg_one_pow_poch (m : ℕ) (t : ℂ) :
    thetaDiffOp (fun u ↦ (-1 : ℂ) ^ m * poch (-u) m) t =
      (m : ℂ) * ((-1 : ℂ) ^ m * poch (-t) m) := by
  cases m with
  | zero => simp [thetaDiffOp_apply]
  | succ m =>
    rw [thetaDiffOp_apply]
    have h1 : poch (-t) (m + 1) = (-t) * poch (-t + 1) m := poch_succ_left (-t) m
    have h2 : poch (-(t - 1)) (m + 1) = poch (-t + 1) m * (-t + 1 + m) := by
      have heq : -(t - 1) = -t + 1 := by ring
      rw [heq, poch_succ_right]
    rw [h1, h2]
    push_cast
    ring

/-- Action of `Θ_t` on the scaled Pochhammer monomial `(-1)^{n k} (-t)_{n k}`:
`Θ_t ((-1)^{n k} (-t)_{n k}) = n * k * (-1)^{n k} * (-t)_{n k}`. -/
theorem thetaDiffOp_neg_one_pow_poch_mul (n k : ℕ) (t : ℂ) :
    thetaDiffOp (fun u ↦ (-1 : ℂ) ^ (n * k) * poch (-u) (n * k)) t =
      (n : ℂ) * (k : ℂ) * ((-1 : ℂ) ^ (n * k) * poch (-t) (n * k)) := by
  simpa [Nat.cast_mul] using thetaDiffOp_neg_one_pow_poch (n * k) t

/-! ### 2. Euler Differential Operator `θ = x · d/dx` and Iterated Derivatives -/

/-- The Euler differential operator `(θ f)(x) = x * deriv f x`. -/
def eulerOp (f : ℂ → ℂ) (x : ℂ) : ℂ :=
  x * deriv f x

theorem eulerOp_def (f : ℂ → ℂ) : eulerOp f = fun x ↦ x * deriv f x := rfl

@[simp, grind =]
theorem eulerOp_apply (f : ℂ → ℂ) (x : ℂ) : eulerOp f x = x * deriv f x := rfl

theorem eulerOp_pow (m : ℕ) (x : ℂ) :
    eulerOp (fun u ↦ u ^ m) x = (m : ℂ) * x ^ m := by
  rw [eulerOp_apply]
  have hd : HasDerivAt (fun u : ℂ ↦ u ^ m) ((m : ℂ) * x ^ (m - 1)) x := hasDerivAt_pow m x
  rw [hd.deriv]
  cases m with
  | zero => simp
  | succ m => simp [pow_succ]; ring

theorem eulerOp_const_mul (c : ℂ) (f : ℂ → ℂ) (x : ℂ) :
    eulerOp (fun u ↦ c * f u) x = c * eulerOp f x := by
  rw [eulerOp_apply, eulerOp_apply, deriv_const_mul_field]
  ring

theorem eulerOp_sum {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ) (x : ℂ)
    (hf : ∀ i ∈ s, DifferentiableAt ℂ (f i) x) :
    eulerOp (fun u ↦ ∑ i ∈ s, f i u) x = ∑ i ∈ s, eulerOp (f i) x := by
  rw [eulerOp_apply, deriv_fun_sum hf, Finset.mul_sum]
  rfl

/-- Iterated `r`-th derivative of a monomial `u ↦ u ^ m`:
`(d/du)^r (u^m) = (m.descFactorial r) * u ^ (m - r)`. -/
theorem iteratedDeriv_pow_nat (m r : ℕ) (x : ℂ) :
    iteratedDeriv r (fun u : ℂ ↦ u ^ m) x = (m.descFactorial r : ℂ) * x ^ (m - r) := by
  induction r generalizing m with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ']
    have hfn : deriv (fun u : ℂ ↦ u ^ m) = fun u : ℂ ↦ (m : ℂ) * u ^ (m - 1) := by
      ext u
      exact (hasDerivAt_pow m u).deriv
    rw [hfn, iteratedDeriv_const_mul_field, ih (m - 1)]
    cases m with
    | zero => simp [Nat.descFactorial]
    | succ m =>
      simp only [Nat.add_sub_cancel, Nat.succ_descFactorial_succ, Nat.cast_mul,
        show m + 1 - (r + 1) = m - r by omega]
      ring

/-- Iterated `r`-th derivative of a finite linear combination of smooth functions on an open set. -/
theorem iteratedDeriv_fun_sum_smooth {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (r : ℕ) {U : Set ℂ} (hU : IsOpen U) (hf : ∀ i ∈ s, ContDiffOn ℂ r (f i) U)
    {x : ℂ} (hx : x ∈ U) :
    iteratedDeriv r (fun u ↦ ∑ i ∈ s, f i u) x = ∑ i ∈ s, iteratedDeriv r (f i) x :=
  iteratedDeriv_fun_sum fun i hi ↦ (hf i hi).contDiffAt (hU.mem_nhds hx)

/-- Iterated `r`-th derivative of `u ↦ u ^ α` on `Complex.slitPlane`:
`(d/du)^r (u^α) = (-1)^r (-α)_r u^(α - r)`. -/
theorem iteratedDeriv_cpow_slitPlane (α : ℂ) (r : ℕ) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    iteratedDeriv r (fun u : ℂ ↦ u ^ α) x =
      (-1 : ℂ) ^ r * poch (-α) r * x ^ (α - r) := by
  induction r generalizing α x with
  | zero => simp
  | succ r ih =>
    rw [iteratedDeriv_succ']
    have hev : deriv (fun u : ℂ ↦ u ^ α) =ᶠ[𝓝 x] fun u : ℂ ↦ α * u ^ (α - 1) := by
      refine Filter.eventuallyEq_iff_exists_mem.mpr
        ⟨Complex.slitPlane, Complex.isOpen_slitPlane.mem_nhds hx, fun u hu ↦ ?_⟩
      simpa using ((hasDerivAt_id u).cpow_const hu).deriv
    have hev_iter : iteratedDeriv r (deriv (fun u : ℂ ↦ u ^ α)) x =
        iteratedDeriv r (fun u : ℂ ↦ α * u ^ (α - 1)) x :=
      hev.iteratedDeriv_eq r
    rw [hev_iter, iteratedDeriv_const_mul_field, ih (α - 1) hx, poch_succ_left, pow_succ]
    have hexp : α - 1 - (r : ℂ) = α - ((r + 1 : ℕ) : ℂ) := by push_cast; ring
    have harg : -α + 1 = -(α - 1) := by ring
    rw [hexp, harg]
    ring

/-- Smoothness of `u ↦ u ^ α` on `Complex.slitPlane` for every `α : ℂ`. -/
theorem contDiffOn_cpow_slitPlane (α : ℂ) (r : ℕ) :
    ContDiffOn ℂ r (fun u : ℂ ↦ u ^ α) Complex.slitPlane := by
  have han : AnalyticOnNhd ℂ (fun u : ℂ ↦ u ^ α) Complex.slitPlane := fun u hu ↦
    analyticAt_id.cpow analyticAt_const hu
  exact han.contDiffOn Complex.isOpen_slitPlane.uniqueDiffOn

/-! ### 3. Gamma Integral and 2D Simplex Beta Integral -/

/-- Euler's Gamma integral in rising-factorial form: for `0 < a.re` and `m : ℕ`,
`∫ u in Ioi 0, exp (-u) * u^(a + m - 1) = Γ(a) * (a)_m`. -/
theorem gammaIntegral_add_nat {a : ℂ} (ha : 0 < a.re) (m : ℕ) :
    ∫ u : ℝ in Set.Ioi (0 : ℝ),
        (Real.exp (-u) : ℂ) * (u : ℂ) ^ (a + (m : ℂ) - 1) =
      Complex.Gamma a * poch a m := by
  have ham : 0 < (a + (m : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hfree : NonPosIntFree a := fun n h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have hΓ := Complex.Gamma_eq_integral ham
  rw [Complex.GammaIntegral] at hΓ
  have heq : (∫ u : ℝ in Set.Ioi (0 : ℝ),
      (Real.exp (-u) : ℂ) * (u : ℂ) ^ (a + (m : ℂ) - 1)) =
      Complex.Gamma (a + (m : ℂ)) := hΓ.symm
  rw [heq, poch_eq_Gamma_div hfree m]
  have hΓne : Complex.Gamma a ≠ 0 := Complex.Gamma_ne_zero_of_re_pos ha
  field_simp [hΓne]

/-- Integrability of the Gamma integrand `u ↦ exp (-u) * u^(a - 1)` on `(0, ∞)` for `0 < a.re`. -/
theorem integrableOn_gammaIntegrand {a : ℂ} (ha : 0 < a.re) :
    IntegrableOn (fun u : ℝ ↦ (Real.exp (-u) : ℂ) * (u : ℂ) ^ (a - 1)) (Set.Ioi 0) := by
  have h := Complex.GammaIntegral_convergent ha
  refine h.congr (ae_restrict_of_forall_mem measurableSet_Ioi fun u _ ↦ ?_)
  simp

/-- The open 2D unit simplex `{(u, v) ∈ ℝ × ℝ | 0 < u ∧ 0 < v ∧ u + v < 1}`. -/
def simplex2D : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ 0 < p.2 ∧ p.1 + p.2 < 1}

theorem measurableSet_simplex2D : MeasurableSet simplex2D := by
  have h1 : MeasurableSet {p : ℝ × ℝ | 0 < p.1} :=
    measurableSet_lt measurable_const measurable_fst
  have h2 : MeasurableSet {p : ℝ × ℝ | 0 < p.2} :=
    measurableSet_lt measurable_const measurable_snd
  have h3 : MeasurableSet {p : ℝ × ℝ | p.1 + p.2 < 1} :=
    measurableSet_lt (measurable_fst.add measurable_snd) measurable_const
  exact h1.inter (h2.inter h3)

/-- Helper: Beta integral on `(0, 1)` as a set integral over `Ioo 0 1`. -/
theorem integral_Ioo_beta {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) :
    ∫ t : ℝ in Set.Ioo (0 : ℝ) 1, (t : ℂ) ^ (α - 1) * ((1 - t : ℝ) : ℂ) ^ (β - 1) =
      Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β) := by
  have hbi := Complex.Gamma_mul_Gamma_eq_betaIntegral hα hβ
  have hΓne : Complex.Gamma (α + β) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp only [Complex.add_re]; linarith)
  have hval : Complex.betaIntegral α β =
      Complex.Gamma α * Complex.Gamma β / Complex.Gamma (α + β) :=
    (eq_div_iff hΓne).mpr (by rw [mul_comm]; exact hbi.symm)
  rw [← hval, Complex.betaIntegral, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  refine setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ ?_
  push_cast
  rfl

/-- Integrability of the complex Beta integrand on `Ioo 0 1` for `0 < α.re, 0 < β.re`. -/
theorem integrableOn_Ioo_beta {α β : ℂ} (hα : 0 < α.re) (hβ : 0 < β.re) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ (α - 1) * ((1 - t : ℝ) : ℂ) ^ (β - 1))
      (Set.Ioo (0 : ℝ) 1) := by
  have hconv := Complex.betaIntegral_convergent hα hβ
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hconv
  refine hconv.congr (ae_restrict_of_forall_mem measurableSet_Ioo fun t _ ↦ ?_)
  push_cast
  rfl

/-- Iterated integral on the 2D simplex evaluating the Dirichlet/Beta integral:
for `0 < α.re`, `0 < β.re`, `0 < γ.re`,
`∫ u in Ioo 0 1, ∫ v in Ioo 0 (1 - u), u^(α-1) v^(β-1) (1 - u - v)^(γ-1) = Γ(α) Γ(β) Γ(γ) /
Γ(α + β + γ)`. -/
theorem simplexBeta_iterated_eq_gamma {α β γ : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re) (hγ : 0 < γ.re) :
    ∫ u : ℝ in Set.Ioo (0 : ℝ) 1,
      (∫ v : ℝ in Set.Ioo (0 : ℝ) (1 - u),
        (u : ℂ) ^ (α - 1) * (v : ℂ) ^ (β - 1) * ((1 - u - v : ℝ) : ℂ) ^ (γ - 1)) =
      Complex.Gamma α * Complex.Gamma β * Complex.Gamma γ / Complex.Gamma (α + β + γ) := by
  have hinner : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      (∫ v : ℝ in Set.Ioo (0 : ℝ) (1 - u),
        (u : ℂ) ^ (α - 1) * (v : ℂ) ^ (β - 1) * ((1 - u - v : ℝ) : ℂ) ^ (γ - 1)) =
      (u : ℂ) ^ (α - 1) * ((1 - u : ℝ) : ℂ) ^ (β + γ - 1) *
        (Complex.Gamma β * Complex.Gamma γ / Complex.Gamma (β + γ)) := by
    intro u hu
    have h1u : 0 < 1 - u := sub_pos.mpr hu.2
    have hpull : (∫ v : ℝ in Set.Ioo (0 : ℝ) (1 - u),
        (u : ℂ) ^ (α - 1) * (v : ℂ) ^ (β - 1) * ((1 - u - v : ℝ) : ℂ) ^ (γ - 1)) =
        (u : ℂ) ^ (α - 1) *
          (∫ v : ℝ in Set.Ioo (0 : ℝ) (1 - u),
            (v : ℂ) ^ (β - 1) * ((1 - u - v : ℝ) : ℂ) ^ (γ - 1)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
      ring
    rw [hpull]
    have hscaled := Complex.betaIntegral_scaled β γ h1u
    rw [intervalIntegral.integral_of_le h1u.le, integral_Ioc_eq_integral_Ioo] at hscaled
    have hbi : Complex.betaIntegral β γ =
        Complex.Gamma β * Complex.Gamma γ / Complex.Gamma (β + γ) := by
      have hΓne : Complex.Gamma (β + γ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
        simp only [Complex.add_re]; linarith)
      exact (eq_div_iff hΓne).mpr (by
        rw [mul_comm]
        exact (Complex.Gamma_mul_Gamma_eq_betaIntegral hβ hγ).symm)
    have hint_eq : (∫ v : ℝ in Set.Ioo (0 : ℝ) (1 - u),
        (v : ℂ) ^ (β - 1) * ((1 - u - v : ℝ) : ℂ) ^ (γ - 1)) =
        ((1 - u : ℝ) : ℂ) ^ (β + γ - 1) * Complex.betaIntegral β γ := by
      rw [← hscaled]
      refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ ?_
      push_cast
      rfl
    rw [hint_eq, hbi]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner, integral_mul_const]
  have hβγ : 0 < (β + γ).re := by simp only [Complex.add_re]; linarith
  rw [integral_Ioo_beta hα hβγ]
  have hΓβγ : Complex.Gamma (β + γ) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hβγ
  have hassoc : α + (β + γ) = α + β + γ := (add_assoc α β γ).symm
  rw [hassoc]
  field_simp [hΓβγ]

/-- Integrability of the 2D simplex Beta kernel on `simplex2D` (for `0 < α.re, β.re, γ.re`). -/
theorem integrableOn_simplex2D_beta {α β γ : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re) (hγ : 0 < γ.re) :
    IntegrableOn
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (α - 1) * (p.2 : ℂ) ^ (β - 1) *
        ((1 - p.1 - p.2 : ℝ) : ℂ) ^ (γ - 1))
      simplex2D := by
  have hmeas : AEStronglyMeasurable
      (fun p : ℝ × ℝ ↦ (p.1 : ℂ) ^ (α - 1) * (p.2 : ℂ) ^ (β - 1) *
        ((1 - p.1 - p.2 : ℝ) : ℂ) ^ (γ - 1))
      (volume.restrict simplex2D) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_simplex2D
    intro p hp
    have hp1 : (p.1 : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hp.1)
    have hp2 : (p.2 : ℂ) ∈ Complex.slitPlane := Or.inl (by simpa using hp.2.1)
    have hp3 : ((1 - p.1 - p.2 : ℝ) : ℂ) ∈ Complex.slitPlane :=
      Or.inl (by simp; linarith [hp.2.2])
    have hc1 : ContinuousAt (fun q : ℝ × ℝ ↦ (q.1 : ℂ) ^ (α - 1)) p :=
      (Complex.continuous_ofReal.comp continuous_fst).continuousAt.cpow continuousAt_const hp1
    have hc2 : ContinuousAt (fun q : ℝ × ℝ ↦ (q.2 : ℂ) ^ (β - 1)) p :=
      (Complex.continuous_ofReal.comp continuous_snd).continuousAt.cpow continuousAt_const hp2
    have hc3 : ContinuousAt (fun q : ℝ × ℝ ↦ ((1 - q.1 - q.2 : ℝ) : ℂ) ^ (γ - 1)) p :=
      (Complex.continuous_ofReal.comp
        ((continuous_const.sub continuous_fst).sub continuous_snd)).continuousAt.cpow
          continuousAt_const hp3
    exact ((hc1.mul hc2).mul hc3).continuousWithinAt
  rw [IntegrableOn, ← integrable_norm_iff hmeas]
  have hnorm_eq : ∀ p ∈ simplex2D,
      ‖(p.1 : ℂ) ^ (α - 1) * (p.2 : ℂ) ^ (β - 1) * ((1 - p.1 - p.2 : ℝ) : ℂ) ^ (γ - 1)‖ =
      p.1 ^ (α.re - 1) * p.2 ^ (β.re - 1) * (1 - p.1 - p.2) ^ (γ.re - 1) := by
    intro p hp
    have h1 : 0 < p.1 := hp.1
    have h2 : 0 < p.2 := hp.2.1
    have h3 : 0 < 1 - p.1 - p.2 := by linarith [hp.2.2]
    rw [norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos h1,
      Complex.norm_cpow_eq_rpow_re_of_pos h2, Complex.norm_cpow_eq_rpow_re_of_pos h3]
    simp
  change IntegrableOn _ simplex2D volume
  rw [← integrable_indicator_iff measurableSet_simplex2D]
  have hmeas_ind : AEStronglyMeasurable
      (simplex2D.indicator fun p : ℝ × ℝ ↦
        ‖(p.1 : ℂ) ^ (α - 1) * (p.2 : ℂ) ^ (β - 1) * ((1 - p.1 - p.2 : ℝ) : ℂ) ^ (γ - 1)‖)
      volume :=
    (aestronglyMeasurable_indicator_iff measurableSet_simplex2D).mpr hmeas.norm
  refine ⟨hmeas_ind, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall fun p ↦ by
    by_cases hp : p ∈ simplex2D
    · rw [Set.indicator_of_mem hp]
      exact norm_nonneg _
    · simp [hp])]
  -- Rewrite via Tonelli (`lintegral_prod`)
  have hmeas_enn : Measurable fun p : ℝ × ℝ ↦
      ENNReal.ofReal (simplex2D.indicator (fun q : ℝ × ℝ ↦
        q.1 ^ (α.re - 1) * q.2 ^ (β.re - 1) * (1 - q.1 - q.2) ^ (γ.re - 1)) p) := by
    refine Measurable.ennreal_ofReal (Measurable.indicator ?_ measurableSet_simplex2D)
    fun_prop
  have hcongr : (fun p : ℝ × ℝ ↦
      ENNReal.ofReal (simplex2D.indicator (fun q : ℝ × ℝ ↦
        ‖(q.1 : ℂ) ^ (α - 1) * (q.2 : ℂ) ^ (β - 1) *
          ((1 - q.1 - q.2 : ℝ) : ℂ) ^ (γ - 1)‖) p)) =
      fun p : ℝ × ℝ ↦
      ENNReal.ofReal (simplex2D.indicator (fun q : ℝ × ℝ ↦
        q.1 ^ (α.re - 1) * q.2 ^ (β.re - 1) * (1 - q.1 - q.2) ^ (γ.re - 1)) p) := by
    ext p
    by_cases hp : p ∈ simplex2D
    · rw [Set.indicator_of_mem hp, Set.indicator_of_mem hp, hnorm_eq p hp]
    · simp [hp]
  rw [hcongr]
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  rw [hvol, lintegral_prod _ hmeas_enn.aemeasurable]
  -- Evaluate the inner lintegral for each `u`
  have hinner_le : ∀ u : ℝ,
      (∫⁻ v : ℝ, ENNReal.ofReal (simplex2D.indicator (fun q : ℝ × ℝ ↦
        q.1 ^ (α.re - 1) * q.2 ^ (β.re - 1) * (1 - q.1 - q.2) ^ (γ.re - 1)) (u, v))) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun u : ℝ ↦
        ENNReal.ofReal (u ^ (α.re - 1) * (1 - u) ^ (β.re + γ.re - 1) *
          (Real.Gamma β.re * Real.Gamma γ.re / Real.Gamma (β.re + γ.re)))) u := by
    intro u
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hu]
      have h1u : 0 < 1 - u := sub_pos.mpr hu.2
      have hind_v : ∀ v : ℝ,
          ENNReal.ofReal (simplex2D.indicator (fun q : ℝ × ℝ ↦
            q.1 ^ (α.re - 1) * q.2 ^ (β.re - 1) * (1 - q.1 - q.2) ^ (γ.re - 1)) (u, v)) =
          (Set.Ioo (0 : ℝ) (1 - u)).indicator (fun v : ℝ ↦
            ENNReal.ofReal (u ^ (α.re - 1) * v ^ (β.re - 1) * (1 - u - v) ^ (γ.re - 1))) v := by
        intro v
        by_cases hv : v ∈ Set.Ioo (0 : ℝ) (1 - u)
        · have hmem : (u, v) ∈ simplex2D := ⟨hu.1, hv.1, by linarith [hv.2]⟩
          rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hv]
        · have hmem : (u, v) ∉ simplex2D := fun h ↦ hv ⟨h.2.1, by linarith [h.2.2]⟩
          simp [hv, hmem]
      simp_rw [hind_v, lintegral_indicator measurableSet_Ioo]
      have hint_v : IntegrableOn (fun v : ℝ ↦
          u ^ (α.re - 1) * v ^ (β.re - 1) * (1 - u - v) ^ (γ.re - 1)) (Set.Ioo 0 (1 - u)) := by
        have hbi_c := Complex.betaIntegral_convergent (u := (β.re : ℂ)) (v := (γ.re : ℂ))
          (by simpa using hβ) (by simpa using hγ)
        have hbi_r : IntegrableOn (fun t : ℝ ↦ t ^ (β.re - 1) * (1 - t) ^ (γ.re - 1))
            (Set.Ioo 0 1) := by
          rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hbi_c
          refine (hbi_c.norm).congr (ae_restrict_of_forall_mem measurableSet_Ioo fun t ht ↦ ?_)
          have h1t : 0 < 1 - t := sub_pos.mpr ht.2
          dsimp only
          rw [norm_mul, show (1 - (t : ℂ)) = ((1 - t : ℝ) : ℂ) by push_cast; rfl,
            Complex.norm_cpow_eq_rpow_re_of_pos ht.1, Complex.norm_cpow_eq_rpow_re_of_pos h1t]
          simp
        -- Scale `t ↦ (1 - u) * t` from `Ioo 0 1` to `Ioo 0 (1 - u)`
        have hcomp : IntegrableOn (fun v : ℝ ↦
            (v / (1 - u)) ^ (β.re - 1) * (1 - v / (1 - u)) ^ (γ.re - 1)) (Set.Ioo 0 (1 - u)) := by
          have hbi_ind : Integrable ((Set.Ioo (0 : ℝ) 1).indicator
              fun t : ℝ ↦ t ^ (β.re - 1) * (1 - t) ^ (γ.re - 1)) volume :=
            (integrable_indicator_iff measurableSet_Ioo).mpr hbi_r
          have h := hbi_ind.comp_mul_left' (inv_ne_zero h1u.ne')
          have hcongr_ind : (fun v : ℝ ↦ (Set.Ioo (0 : ℝ) 1).indicator
                (fun t : ℝ ↦ t ^ (β.re - 1) * (1 - t) ^ (γ.re - 1)) ((1 - u)⁻¹ * v)) =
              (Set.Ioo (0 : ℝ) (1 - u)).indicator
                (fun v : ℝ ↦ (v / (1 - u)) ^ (β.re - 1) * (1 - v / (1 - u)) ^ (γ.re - 1)) := by
            ext v
            by_cases hv : v ∈ Set.Ioo (0 : ℝ) (1 - u)
            · have hv1 : (1 - u)⁻¹ * v ∈ Set.Ioo (0 : ℝ) 1 :=
                ⟨mul_pos (inv_pos.mpr h1u) hv.1, (inv_mul_lt_one₀ h1u).mpr hv.2⟩
              rw [Set.indicator_of_mem hv1, Set.indicator_of_mem hv, div_eq_inv_mul]
            · have hv1 : (1 - u)⁻¹ * v ∉ Set.Ioo (0 : ℝ) 1 := by
                rintro ⟨h0, h1⟩
                exact hv ⟨pos_of_mul_pos_right h0 (inv_pos.mpr h1u).le, (inv_mul_lt_one₀ h1u).mp h1⟩
              rw [Set.indicator_of_notMem hv1, Set.indicator_of_notMem hv]
          rw [hcongr_ind, integrable_indicator_iff measurableSet_Ioo] at h
          exact h
        refine (hcomp.const_mul
            (u ^ (α.re - 1) * (1 - u) ^ (β.re - 1) * (1 - u) ^ (γ.re - 1))).congr
          (ae_restrict_of_forall_mem measurableSet_Ioo fun v hv ↦ ?_)
        have h1uv : 0 < 1 - u - v := sub_pos.mpr hv.2
        have hdv : 1 - v / (1 - u) = (1 - u - v) / (1 - u) := by field_simp [h1u.ne']
        dsimp only
        rw [hdv, Real.div_rpow hv.1.le h1u.le, Real.div_rpow h1uv.le h1u.le]
        have hne1 : (1 - u) ^ (β.re - 1) ≠ 0 := (Real.rpow_pos_of_pos h1u _).ne'
        have hne2 : (1 - u) ^ (γ.re - 1) ≠ 0 := (Real.rpow_pos_of_pos h1u _).ne'
        field_simp [hne1, hne2]
      have hnn : 0 ≤ᵐ[volume.restrict (Set.Ioo 0 (1 - u))]
          fun v : ℝ ↦ u ^ (α.re - 1) * v ^ (β.re - 1) * (1 - u - v) ^ (γ.re - 1) := by
        refine ae_restrict_of_forall_mem measurableSet_Ioo fun v hv ↦ ?_
        have h1uv : 0 ≤ 1 - u - v := by linarith [hv.2]
        exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg hv.1.le _))
          (Real.rpow_nonneg h1uv _)
      rw [← ofReal_integral_eq_lintegral_ofReal hint_v hnn]
      congr 1
      -- Compare the real integral to the real part of `Complex.betaIntegral_scaled`
      have hsc := Complex.betaIntegral_scaled (β.re : ℂ) (γ.re : ℂ) h1u
      rw [intervalIntegral.integral_of_le h1u.le, integral_Ioc_eq_integral_Ioo] at hsc
      have hbi_eq : Complex.betaIntegral (β.re : ℂ) (γ.re : ℂ) =
          ((Real.Gamma β.re * Real.Gamma γ.re / Real.Gamma (β.re + γ.re) : ℝ) : ℂ) := by
        have hΓne : Complex.Gamma ((β.re : ℂ) + (γ.re : ℂ)) ≠ 0 :=
          Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
        have h1 := Complex.Gamma_mul_Gamma_eq_betaIntegral (s := (β.re : ℂ)) (t := (γ.re : ℂ))
          (by simpa using hβ) (by simpa using hγ)
        have h2 : Complex.betaIntegral (β.re : ℂ) (γ.re : ℂ) =
            Complex.Gamma (β.re : ℂ) * Complex.Gamma (γ.re : ℂ) /
              Complex.Gamma ((β.re : ℂ) + (γ.re : ℂ)) :=
          (eq_div_iff hΓne).mpr (by rw [mul_comm]; exact h1.symm)
        rw [h2, ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal,
          Complex.Gamma_ofReal]
        push_cast; rfl
      have hre_int : (∫ v : ℝ in Set.Ioo (0 : ℝ) (1 - u),
          v ^ (β.re - 1) * (1 - u - v) ^ (γ.re - 1)) =
          (1 - u) ^ (β.re + γ.re - 1) *
            (Real.Gamma β.re * Real.Gamma γ.re / Real.Gamma (β.re + γ.re)) := by
        have hcast : ((∫ v : ℝ in Set.Ioo (0 : ℝ) (1 - u),
            v ^ (β.re - 1) * (1 - u - v) ^ (γ.re - 1) : ℝ) : ℂ) =
            ∫ v : ℝ in Set.Ioo (0 : ℝ) (1 - u),
              (v : ℂ) ^ ((β.re : ℂ) - 1) * ((1 - u : ℝ) - (v : ℂ)) ^ ((γ.re : ℂ) - 1) := by
          have hint_ofReal : ((∫ v : ℝ in Set.Ioo (0 : ℝ) (1 - u),
              v ^ (β.re - 1) * (1 - u - v) ^ (γ.re - 1) : ℝ) : ℂ) =
              ∫ v : ℝ in Set.Ioo (0 : ℝ) (1 - u),
                ((v ^ (β.re - 1) * (1 - u - v) ^ (γ.re - 1) : ℝ) : ℂ) :=
            (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioo (0 : ℝ) (1 - u)))
              (f := fun v : ℝ ↦ v ^ (β.re - 1) * (1 - u - v) ^ (γ.re - 1))).symm
          rw [hint_ofReal]
          refine setIntegral_congr_fun measurableSet_Ioo fun v hv ↦ ?_
          have h1uv : 0 ≤ 1 - u - v := by linarith [hv.2]
          rw [Complex.ofReal_mul, Complex.ofReal_cpow hv.1.le, Complex.ofReal_cpow h1uv]
          push_cast; rfl
        have hsc' : ((∫ v : ℝ in Set.Ioo (0 : ℝ) (1 - u),
            v ^ (β.re - 1) * (1 - u - v) ^ (γ.re - 1) : ℝ) : ℂ) =
            (((1 - u) ^ (β.re + γ.re - 1) *
              (Real.Gamma β.re * Real.Gamma γ.re / Real.Gamma (β.re + γ.re)) : ℝ) : ℂ) := by
          rw [hcast, hsc, hbi_eq, Complex.ofReal_mul, Complex.ofReal_cpow h1u.le]
          push_cast; rfl
        exact Complex.ofReal_injective hsc'
      have hpull_r : (∫ v : ℝ in Set.Ioo (0 : ℝ) (1 - u),
          u ^ (α.re - 1) * v ^ (β.re - 1) * (1 - u - v) ^ (γ.re - 1)) =
          u ^ (α.re - 1) * (∫ v : ℝ in Set.Ioo (0 : ℝ) (1 - u),
            v ^ (β.re - 1) * (1 - u - v) ^ (γ.re - 1)) := by
        rw [← integral_const_mul]
        refine setIntegral_congr_fun measurableSet_Ioo fun v _ ↦ by ring
      rw [hpull_r, hre_int]
      ring
    · rw [Set.indicator_of_notMem hu]
      have hzero : ∀ v : ℝ, (u, v) ∉ simplex2D := fun v h ↦
        hu ⟨h.1, by linarith [h.2.1, h.2.2]⟩
      simp [hzero]
  simp_rw [hinner_le, lintegral_indicator measurableSet_Ioo]
  have houter : IntegrableOn (fun u : ℝ ↦ u ^ (α.re - 1) * (1 - u) ^ (β.re + γ.re - 1) *
      (Real.Gamma β.re * Real.Gamma γ.re / Real.Gamma (β.re + γ.re))) (Set.Ioo 0 1) := by
    have hbi_c := Complex.betaIntegral_convergent (u := (α.re : ℂ)) (v := ((β.re + γ.re : ℝ) : ℂ))
      (by simpa using hα) (by simp; linarith)
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le zero_le_one] at hbi_c
    have hbi_r : IntegrableOn (fun u : ℝ ↦ u ^ (α.re - 1) * (1 - u) ^ (β.re + γ.re - 1))
        (Set.Ioo 0 1) := by
      refine (hbi_c.norm).congr (ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_)
      have h1u : 0 < 1 - u := sub_pos.mpr hu.2
      dsimp only
      rw [norm_mul, show (1 - (u : ℂ)) = ((1 - u : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_cpow_eq_rpow_re_of_pos hu.1, Complex.norm_cpow_eq_rpow_re_of_pos h1u]
      simp
    exact hbi_r.mul_const _
  have hnn_outer : 0 ≤ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] fun u : ℝ ↦
      u ^ (α.re - 1) * (1 - u) ^ (β.re + γ.re - 1) *
        (Real.Gamma β.re * Real.Gamma γ.re / Real.Gamma (β.re + γ.re)) := by
    refine ae_restrict_of_forall_mem measurableSet_Ioo fun u hu ↦ ?_
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu.2.le
    have hΓpos : 0 ≤ Real.Gamma β.re * Real.Gamma γ.re / Real.Gamma (β.re + γ.re) :=
      div_nonneg (mul_nonneg (Real.Gamma_pos_of_pos hβ).le (Real.Gamma_pos_of_pos hγ).le)
        (Real.Gamma_pos_of_pos (by linarith)).le
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hu.1.le _) (Real.rpow_nonneg h1u _)) hΓpos
  rw [← ofReal_integral_eq_lintegral_ofReal houter hnn_outer]
  exact ENNReal.ofReal_lt_top

/-- The 2D simplex Beta integral: for `0 < α.re`, `0 < β.re`, `0 < γ.re`,
`∫ p in simplex2D, p.1^(α-1) p.2^(β-1) (1 - p.1 - p.2)^(γ-1) = Γ(α) Γ(β) Γ(γ) / Γ(α + β + γ)`. -/
theorem simplexBeta_eq_gamma {α β γ : ℂ}
    (hα : 0 < α.re) (hβ : 0 < β.re) (hγ : 0 < γ.re) :
    ∫ p : ℝ × ℝ in simplex2D,
        (p.1 : ℂ) ^ (α - 1) * (p.2 : ℂ) ^ (β - 1) * ((1 - p.1 - p.2 : ℝ) : ℂ) ^ (γ - 1) =
      Complex.Gamma α * Complex.Gamma β * Complex.Gamma γ / Complex.Gamma (α + β + γ) := by
  have hint := integrableOn_simplex2D_beta hα hβ hγ
  rw [← integral_indicator measurableSet_simplex2D]
  have hint_ind : Integrable (simplex2D.indicator fun p : ℝ × ℝ ↦
      (p.1 : ℂ) ^ (α - 1) * (p.2 : ℂ) ^ (β - 1) * ((1 - p.1 - p.2 : ℝ) : ℂ) ^ (γ - 1)) volume :=
    (integrable_indicator_iff measurableSet_simplex2D).mpr hint
  have hvol : (volume : Measure (ℝ × ℝ)) = volume.prod volume := rfl
  rw [hvol, integral_prod _ hint_ind]
  have hslice : ∀ u : ℝ,
      (∫ v : ℝ, simplex2D.indicator (fun p : ℝ × ℝ ↦
        (p.1 : ℂ) ^ (α - 1) * (p.2 : ℂ) ^ (β - 1) * ((1 - p.1 - p.2 : ℝ) : ℂ) ^ (γ - 1)) (u, v)) =
      (Set.Ioo (0 : ℝ) 1).indicator (fun u : ℝ ↦
        ∫ v : ℝ in Set.Ioo (0 : ℝ) (1 - u),
          (u : ℂ) ^ (α - 1) * (v : ℂ) ^ (β - 1) * ((1 - u - v : ℝ) : ℂ) ^ (γ - 1)) u := by
    intro u
    by_cases hu : u ∈ Set.Ioo (0 : ℝ) 1
    · rw [Set.indicator_of_mem hu, ← integral_indicator measurableSet_Ioo]
      refine integral_congr_ae (Filter.Eventually.of_forall fun v ↦ ?_)
      by_cases hv : v ∈ Set.Ioo (0 : ℝ) (1 - u)
      · have hmem : (u, v) ∈ simplex2D := ⟨hu.1, hv.1, by linarith [hv.2]⟩
        simp [hv, hmem]
      · have hmem : (u, v) ∉ simplex2D := fun h ↦ hv ⟨h.2.1, by linarith [h.2.2]⟩
        simp [hv, hmem]
    · rw [Set.indicator_of_notMem hu]
      have hzero : ∀ v : ℝ, (u, v) ∉ simplex2D := fun v h ↦
        hu ⟨h.1, by linarith [h.2.1, h.2.2]⟩
      simp [hzero]
  simp_rw [hslice]
  rw [integral_indicator measurableSet_Ioo]
  exact simplexBeta_iterated_eq_gamma hα hβ hγ

/-- Rising-factorial form of the 2D simplex Beta integral:
for `0 < b₁.re`, `0 < b₂.re`, `0 < (c - b₁ - b₂).re`, and `m, n : ℕ`,
`(Γ(c) / (Γ(b₁) Γ(b₂) Γ(c - b₁ - b₂))) * ∫ p in simplex2D, u^(b₁+m-1) v^(b₂+n-1)
(1-u-v)^(c-b₁-b₂-1) = (b₁)_m (b₂)_n / (c)_{m+n}`. -/
theorem simplexBeta_poch_ratio {b₁ b₂ c : ℂ}
    (hb₁ : 0 < b₁.re) (hb₂ : 0 < b₂.re) (hcb : 0 < (c - b₁ - b₂).re) (m n : ℕ) :
    Complex.Gamma c / (Complex.Gamma b₁ * Complex.Gamma b₂ * Complex.Gamma (c - b₁ - b₂)) *
        ∫ p : ℝ × ℝ in simplex2D,
          (p.1 : ℂ) ^ (b₁ + (m : ℂ) - 1) * (p.2 : ℂ) ^ (b₂ + (n : ℂ) - 1) *
            ((1 - p.1 - p.2 : ℝ) : ℂ) ^ (c - b₁ - b₂ - 1) =
      poch b₁ m * poch b₂ n / poch c (m + n) := by
  have hb₁m : 0 < (b₁ + (m : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) m]
  have hb₂n : 0 < (b₂ + (n : ℂ)).re := by
    simp only [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hc_re : 0 < c.re := by
    have : (c - b₁ - b₂).re = c.re - b₁.re - b₂.re := by simp
    linarith
  have hfree_b₁ : NonPosIntFree b₁ := fun k h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hfree_b₂ : NonPosIntFree b₂ := fun k h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hfree_c : NonPosIntFree c := fun k h ↦ by
    have hre := congrArg Complex.re h
    simp only [Complex.add_re, Complex.natCast_re, Complex.zero_re] at hre
    linarith [Nat.cast_nonneg (α := ℝ) k]
  rw [simplexBeta_eq_gamma hb₁m hb₂n hcb]
  have hsum_arg : (b₁ + (m : ℂ)) + (b₂ + (n : ℂ)) + (c - b₁ - b₂) = c + ((m + n : ℕ) : ℂ) := by
    push_cast; ring
  rw [hsum_arg, poch_eq_Gamma_div hfree_b₁ m, poch_eq_Gamma_div hfree_b₂ n,
    poch_eq_Gamma_div hfree_c (m + n)]
  have hΓb₁ : Complex.Gamma b₁ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hb₁
  have hΓb₂ : Complex.Gamma b₂ ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hb₂
  have hΓcb : Complex.Gamma (c - b₁ - b₂) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hcb
  have hΓc : Complex.Gamma c ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hc_re
  have hΓcmn : Complex.Gamma (c + ((m + n : ℕ) : ℂ)) ≠ 0 := Complex.Gamma_ne_zero_of_re_pos (by
    simp only [Complex.add_re, Complex.natCast_re]; linarith [Nat.cast_nonneg (α := ℝ) (m + n)])
  field_simp [hΓb₁, hΓb₂, hΓcb, hΓc, hΓcmn]

/-! ### 4. Generalized Complex Binomial Series and Finite-Sum Calculus Helpers -/

/-- Generalized complex binomial series: for `‖z‖ < 1` and any `a : ℂ`,
`∑_{r = 0}^∞ ((a)_r / r!) * z ^ r = (1 - z) ^ (-a)`. -/
theorem hasSum_poch_div_factorial_mul_pow {a z : ℂ} (hz : ‖z‖ < 1) :
    HasSum (fun r : ℕ ↦ poch a r / (r ! : ℂ) * z ^ r) ((1 - z) ^ (-a)) := by
  have hmem : z ∈ Metric.eball (0 : ℂ) 1 := by
    rwa [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
  have hs := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero a).hasSum_sub hmem
  have hdiv : 1 / (1 - z) ^ a = (1 - z) ^ (-a) := by
    rw [one_div, Complex.cpow_neg]
  rw [sub_zero, hdiv] at hs
  refine hs.congr_fun fun r ↦ ?_
  have hr_ne : (r ! : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hchoose : (r ! : ℂ) * Ring.choose (a + r - 1) r = poch a r := by
    have h1 := Ring.descPochhammer_eq_factorial_smul_choose (a + (r : ℂ) - 1) r
    rw [nsmul_eq_mul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval, ← poch_def] at h1
    have harg : a + (r : ℂ) - 1 - (r : ℂ) + 1 = a := by ring
    rw [harg] at h1
    exact h1.symm
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]
  rw [← hchoose]
  field_simp [hr_ne]

/-- `r`-th derivative of a finite linear combination of monomials `∑ m ∈ s, f m * x ^ m`. -/
theorem iteratedDeriv_finset_sum_pow {ι : Type*} (s : Finset ι) (p : ι → ℕ) (f : ι → ℂ)
    (r : ℕ) (x : ℂ) :
    iteratedDeriv r (fun u : ℂ ↦ ∑ i ∈ s, f i * u ^ (p i)) x =
      ∑ i ∈ s, f i * ((p i).descFactorial r : ℂ) * x ^ (p i - r) := by
  have hsmooth : ∀ i ∈ s, ContDiffOn ℂ r (fun u : ℂ ↦ f i * u ^ (p i)) Set.univ := fun i _ ↦
    contDiffOn_const.mul (contDiffOn_id.pow (p i))
  rw [iteratedDeriv_fun_sum_smooth s (fun i u ↦ f i * u ^ (p i)) r isOpen_univ hsmooth
    (Set.mem_univ x)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_pow_nat]
  ring

/-- `r`-th derivative of a finite sum `∑ i ∈ s, f i * x ^ (α + p i)` on `Complex.slitPlane`. -/
theorem iteratedDeriv_finset_sum_cpow_add {ι : Type*} (s : Finset ι) (α : ℂ) (p : ι → ℕ)
    (f : ι → ℂ) (r : ℕ) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    iteratedDeriv r (fun u : ℂ ↦ ∑ i ∈ s, f i * u ^ (α + (p i : ℂ))) x =
      ∑ i ∈ s, f i * ((-1 : ℂ) ^ r * poch (-(α + (p i : ℂ))) r *
        x ^ (α + (p i : ℂ) - (r : ℂ))) := by
  have hsmooth : ∀ i ∈ s,
      ContDiffOn ℂ r (fun u : ℂ ↦ f i * u ^ (α + (p i : ℂ))) Complex.slitPlane :=
    fun i _ ↦ contDiffOn_const.mul (contDiffOn_cpow_slitPlane (α + (p i : ℂ)) r)
  rw [iteratedDeriv_fun_sum_smooth s (fun i u ↦ f i * u ^ (α + (p i : ℂ))) r
    Complex.isOpen_slitPlane hsmooth hx]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_cpow_slitPlane _ r hx]

/-- Action of `eulerOp` in `x` on a finite bivariate polynomial `∑ p ∈ s, c p * x^p.1 * y^p.2`. -/
theorem eulerOp_finset_sum_bivariate_left (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) (x y : ℂ) :
    eulerOp (fun u ↦ ∑ p ∈ s, c p * u ^ p.1 * y ^ p.2) x =
      ∑ p ∈ s, (p.1 : ℂ) * c p * x ^ p.1 * y ^ p.2 := by
  have hdiff : ∀ p ∈ s, DifferentiableAt ℂ (fun u : ℂ ↦ c p * u ^ p.1 * y ^ p.2) x :=
    fun p _ ↦ ((differentiableAt_pow p.1).const_mul (c p)).mul_const (y ^ p.2)
  rw [eulerOp_sum s (fun p u ↦ c p * u ^ p.1 * y ^ p.2) x hdiff]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  have hfn : (fun u : ℂ ↦ c (m, n) * u ^ m * y ^ n) = fun u ↦ (c (m, n) * y ^ n) * u ^ m := by
    ext u; ring
  rw [hfn, eulerOp_const_mul, eulerOp_pow]
  ring

/-- Action of `eulerOp` in `y` on a finite bivariate polynomial `∑ p ∈ s, c p * x^p.1 * y^p.2`. -/
theorem eulerOp_finset_sum_bivariate_right (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) (x y : ℂ) :
    eulerOp (fun v ↦ ∑ p ∈ s, c p * x ^ p.1 * v ^ p.2) y =
      ∑ p ∈ s, (p.2 : ℂ) * c p * x ^ p.1 * y ^ p.2 := by
  have hdiff : ∀ p ∈ s, DifferentiableAt ℂ (fun v : ℂ ↦ c p * x ^ p.1 * v ^ p.2) y :=
    fun p _ ↦ (differentiableAt_pow p.2).const_mul (c p * x ^ p.1)
  rw [eulerOp_sum s (fun p v ↦ c p * x ^ p.1 * v ^ p.2) y hdiff]
  refine Finset.sum_congr rfl fun ⟨m, n⟩ _ ↦ ?_
  rw [eulerOp_const_mul, eulerOp_pow]
  ring

/-- Action of a first-order affine operator `α₀ + α₁ θ + α₂ φ` on a finite bivariate polynomial. -/
theorem affineEulerOp_finset_sum_bivariate (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ)
    (G : ℂ → ℂ → ℂ) (hG : ∀ u v : ℂ, G u v = ∑ p ∈ s, c p * u ^ p.1 * v ^ p.2)
    (α₀ α₁ α₂ x y : ℂ) :
    α₀ * G x y + α₁ * eulerOp (fun u ↦ G u y) x + α₂ * eulerOp (fun v ↦ G x v) y =
      ∑ p ∈ s, ((α₀ + α₁ * (p.1 : ℂ) + α₂ * (p.2 : ℂ)) * c p) * x ^ p.1 * y ^ p.2 := by
  have h1 : eulerOp (fun u ↦ G u y) x = ∑ p ∈ s, (p.1 : ℂ) * c p * x ^ p.1 * y ^ p.2 := by
    simpa only [hG] using eulerOp_finset_sum_bivariate_left s c x y
  have h2 : eulerOp (fun v ↦ G x v) y = ∑ p ∈ s, (p.2 : ℂ) * c p * x ^ p.1 * y ^ p.2 := by
    simpa only [hG] using eulerOp_finset_sum_bivariate_right s c x y
  rw [hG x y, h1, h2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  ring

end Papers.arxiv_2401_07509
