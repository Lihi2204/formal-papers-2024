module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Elias Zikkos, "On exact systems
{t^α · e^{2πint}}_{n ∈ ℤ \ A} in L^2(0,1) which are not Schauder Bases and their
generalizations", arXiv:2406.14260 (v1), https://arxiv.org/abs/2406.14260v1. Original paper
copyright (c) 2024 Elias Zikkos, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See Papers/arxiv_2406_14260/README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Lagrange

/-!
# Trigonometric Polynomials, Vandermonde Interpolation, and Singular-Power $L^2(0, 1)$ Estimates

This module develops the trigonometric polynomial zero-multiplicity theory, Vandermonde linear
algebra, Lagrange interpolation numerators, adjugate cofactor asymptotics, and singular-power
$L^2(0, 1)$ integrability and blow-up estimates underlying the proof of the main theorem of
Elias Zikkos, *On exact systems $\{t^\alpha \cdot e^{2\pi i n t}\}_{n \in \mathbb{Z} \setminus A}$
in $L^2(0, 1)$ which are not Schauder Bases and their generalizations* (`arXiv:2406.14260v1`,
Sections 3.1–3.4), formalized under standard Lean axioms.

## Main declarations

- **Trigonometric polynomials and iterated derivatives at $0$**:
  - `Fourier.trigPoly`, `Fourier.trigPoly_def`, `Fourier.trigPoly_apply`,
    `Fourier.trigPolyComplex`, `Fourier.trigPolyComplex_def`, `Fourier.trigPolyComplex_apply`,
    `Fourier.trigPolyComplex_ofReal`.
  - `Fourier.differentiable_trigPolyComplex`, `Fourier.contDiff_trigPolyComplex`,
    `Fourier.contDiff_trigPoly`, `Fourier.continuous_trigPoly`.
  - `Fourier.iteratedDeriv_trigPolyComplex`, `Fourier.iteratedDeriv_trigPolyComplex_zero`,
    `Fourier.iteratedDeriv_trigPoly`, `Fourier.iteratedDeriv_trigPoly_zero`.
- **Smooth order-of-vanishing factorization**:
  - `Fourier.exists_continuous_eq_pow_mul_of_iteratedDeriv_eq_zero`.
- **Vandermonde zero-multiplicity bound and $L^2(0, 1)$ blow-up**:
  - `Fourier.not_forall_iteratedDeriv_trigPoly_zero_eq_zero`,
    `Fourier.exists_lt_continuous_trigPoly_eq_pow_mul`,
    `Fourier.not_ae_eq_pow_mul_of_memLp_two`,
    `Fourier.not_ae_eq_trigPoly_of_memLp_two`.
- **Vandermonde interpolation and biorthogonal numerator**:
  - `Fourier.vandermondeInterpCoeff`, `Fourier.vandermondeInterpCoeff_def`,
    `Fourier.vandermondeInterpCoeff_apply`,
    `Fourier.mulVec_transpose_vandermonde_vandermondeInterpCoeff`,
    `Fourier.vandermondeInterpCoeff_eq_inv_mulVec`,
    `Fourier.vandermondeInterpCoeff_eq_inv_det_smul_adjugate_mulVec`.
  - `Fourier.interpTrigPoly`, `Fourier.interpTrigPoly_def`, `Fourier.interpTrigPoly_apply`,
    `Fourier.interpTrigPolyComplex`, `Fourier.interpTrigPolyComplex_def`,
    `Fourier.interpTrigPolyComplex_apply`, `Fourier.interpTrigPolyComplex_ofReal`,
    `Fourier.differentiable_interpTrigPolyComplex`, `Fourier.contDiff_interpTrigPoly`,
    `Fourier.continuous_interpTrigPoly`.
  - `Fourier.iteratedDeriv_interpTrigPolyComplex_zero_eq_zero`,
    `Fourier.iteratedDeriv_interpTrigPoly_zero_eq_zero`,
    `Fourier.exists_continuous_interpTrigPoly_eq_pow_mul`,
    `Fourier.memLp_rpow_neg_mul_interpTrigPoly`.
- **Degree-$(M - 1)$ completeness-necessity witness**:
  - `Fourier.exists_real_coeff_trigPoly_vanish_pred`.
- **Adjugate cofactor nonvanishing and asymptotic lower bound**:
  - `Fourier.adjugate_transpose_vandermonde_last`,
    `Fourier.adjugate_transpose_vandermonde_last_ne_zero`,
    `Fourier.exists_pos_vandermondeInterpCoeff_lower_bound`.

## Source correspondence

From `main.tex` (`arXiv:2406.14260v1`):

- `\label{trigpolc}`: `Fourier.trigPoly`, `Fourier.trigPolyComplex`,
  `Fourier.differentiable_trigPolyComplex`, `Fourier.trigPolyComplex_ofReal`,
  `Fourier.contDiff_trigPoly`.
- `\label{zeros}` (Section 3.1): `Fourier.iteratedDeriv_trigPoly_zero`,
  `Fourier.iteratedDeriv_trigPolyComplex_zero`,
  `Fourier.exists_continuous_eq_pow_mul_of_iteratedDeriv_eq_zero`,
  `Fourier.not_forall_iteratedDeriv_trigPoly_zero_eq_zero`,
  `Fourier.exists_lt_continuous_trigPoly_eq_pow_mul`,
  `Fourier.not_ae_eq_pow_mul_of_memLp_two`,
  `Fourier.not_ae_eq_trigPoly_of_memLp_two`.
- `\label{trigpol2}`, `\label{Mc}`, `\label{zeros1}`, `\label{matrixx}` (Section 3.2):
  `Fourier.vandermondeInterpCoeff`, `Fourier.mulVec_transpose_vandermonde_vandermondeInterpCoeff`,
  `Fourier.vandermondeInterpCoeff_eq_inv_mulVec`,
  `Fourier.vandermondeInterpCoeff_eq_inv_det_smul_adjugate_mulVec`,
  `Fourier.interpTrigPoly`, `Fourier.interpTrigPolyComplex`,
  `Fourier.iteratedDeriv_interpTrigPoly_zero_eq_zero`,
  `Fourier.exists_continuous_interpTrigPoly_eq_pow_mul`,
  `Fourier.memLp_rpow_neg_mul_interpTrigPoly`.
- Section 3.3 necessity witness: `Fourier.exists_real_coeff_trigPoly_vanish_pred`.
- `\label{delta}` (Section 3.4): `Fourier.adjugate_transpose_vandermonde_last`,
  `Fourier.adjugate_transpose_vandermonde_last_ne_zero`,
  `Fourier.exists_pos_vandermondeInterpCoeff_lower_bound`.
-/

public noncomputable section

open Filter MeasureTheory Polynomial Set Topology
open scoped ContDiff ENNReal Interval Matrix

namespace Papers.arxiv_2406_14260

namespace Fourier

/-! ### Trigonometric polynomials and iterated derivatives at `0` -/

section TrigPoly

/-- Finite nonharmonic trigonometric polynomial $\sum_{j=1}^M a_j e^{i \Lambda_j t}$ on $\mathbb{R}$
with frequencies $\Lambda : \mathrm{Fin}\,M \to \mathbb{R}$ and complex coefficients
$a : \mathrm{Fin}\,M \to \mathbb{C}$. -/
def trigPoly {M : ℕ} (Λ : Fin M → ℝ) (a : Fin M → ℂ) (t : ℝ) : ℂ :=
  ∑ j : Fin M, a j * Complex.exp (Complex.I * (Λ j : ℂ) * (t : ℂ))

/-- Definitional equality for `Fourier.trigPoly`. -/
theorem trigPoly_def {M : ℕ} (Λ : Fin M → ℝ) (a : Fin M → ℂ) :
    trigPoly Λ a = fun t : ℝ ↦
      ∑ j : Fin M, a j * Complex.exp (Complex.I * (Λ j : ℂ) * (t : ℂ)) := by
  rfl

@[simp, grind =]
theorem trigPoly_apply {M : ℕ} (Λ : Fin M → ℝ) (a : Fin M → ℂ) (t : ℝ) :
    trigPoly Λ a t = ∑ j : Fin M, a j * Complex.exp (Complex.I * (Λ j : ℂ) * (t : ℂ)) := by
  rfl

/-- Entire analytic extension $\sum_{j=1}^M a_j e^{i \Lambda_j z}$ on $\mathbb{C}$ of the
finite nonharmonic trigonometric polynomial `Fourier.trigPoly`. -/
def trigPolyComplex {M : ℕ} (Λ : Fin M → ℝ) (a : Fin M → ℂ) (z : ℂ) : ℂ :=
  ∑ j : Fin M, a j * Complex.exp (Complex.I * (Λ j : ℂ) * z)

/-- Definitional equality for `Fourier.trigPolyComplex`. -/
theorem trigPolyComplex_def {M : ℕ} (Λ : Fin M → ℝ) (a : Fin M → ℂ) :
    trigPolyComplex Λ a = fun z : ℂ ↦
      ∑ j : Fin M, a j * Complex.exp (Complex.I * (Λ j : ℂ) * z) := by
  rfl

@[simp, grind =]
theorem trigPolyComplex_apply {M : ℕ} (Λ : Fin M → ℝ) (a : Fin M → ℂ) (z : ℂ) :
    trigPolyComplex Λ a z = ∑ j : Fin M, a j * Complex.exp (Complex.I * (Λ j : ℂ) * z) := by
  rfl

/-- Restricting `Fourier.trigPolyComplex` to real arguments recovers `Fourier.trigPoly`. -/
theorem trigPolyComplex_ofReal {M : ℕ} (Λ : Fin M → ℝ) (a : Fin M → ℂ) (t : ℝ) :
    trigPolyComplex Λ a (t : ℂ) = trigPoly Λ a t := by
  rfl

/-- The complex trigonometric polynomial `Fourier.trigPolyComplex` is entire (`ℂ`-differentiable
on all of `ℂ`). -/
theorem differentiable_trigPolyComplex {M : ℕ} (Λ : Fin M → ℝ) (a : Fin M → ℂ) :
    Differentiable ℂ (trigPolyComplex Λ a) := by
  rw [trigPolyComplex_def]
  fun_prop

/-- The complex trigonometric polynomial `Fourier.trigPolyComplex` is `C^∞` over `ℂ`. -/
theorem contDiff_trigPolyComplex {M : ℕ} (Λ : Fin M → ℝ) (a : Fin M → ℂ) :
    ContDiff ℂ ∞ (trigPolyComplex Λ a) := by
  rw [trigPolyComplex_def]
  fun_prop

private lemma contDiff_cexp_const_mul_real (c : ℂ) :
    ContDiff ℝ ∞ (fun t : ℝ ↦ Complex.exp (c * (t : ℂ))) := by
  have he : ContDiff ℂ ∞ (fun z : ℂ ↦ Complex.exp (c * z)) := by fun_prop
  exact (he.restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff

/-- The real-variable trigonometric polynomial `Fourier.trigPoly` is smooth (`C^∞` over `ℝ`). -/
theorem contDiff_trigPoly {M : ℕ} (Λ : Fin M → ℝ) (a : Fin M → ℂ) :
    ContDiff ℝ ∞ (trigPoly Λ a) :=
  ((contDiff_trigPolyComplex Λ a).restrict_scalars ℝ).comp Complex.ofRealCLM.contDiff

/-- Continuity of `Fourier.trigPoly` on `ℝ`. -/
theorem continuous_trigPoly {M : ℕ} (Λ : Fin M → ℝ) (a : Fin M → ℂ) :
    Continuous (trigPoly Λ a) :=
  (contDiff_trigPoly Λ a).continuous

private lemma hasDerivAt_cexp_const_mul_complex (c z : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Complex.exp (c * w)) (c * Complex.exp (c * z)) z := by
  have hlin : HasDerivAt (fun w : ℂ ↦ c * w) c z := by
    simpa [mul_one] using (hasDerivAt_id z).const_mul c
  simpa [mul_comm] using hlin.cexp

private lemma hasDerivAt_cexp_const_mul_real (c : ℂ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ Complex.exp (c * (s : ℂ))) (c * Complex.exp (c * (t : ℂ))) t :=
  (hasDerivAt_cexp_const_mul_complex c (t : ℂ)).comp_ofReal

/-- Exact `k`-th complex iterated derivative of `Fourier.trigPolyComplex` at any `z : ℂ`. -/
theorem iteratedDeriv_trigPolyComplex {M : ℕ} (Λ : Fin M → ℝ) (a : Fin M → ℂ) (k : ℕ) (z : ℂ) :
    iteratedDeriv k (trigPolyComplex Λ a) z =
      ∑ j : Fin M, a j * (Complex.I * (Λ j : ℂ)) ^ k *
        Complex.exp (Complex.I * (Λ j : ℂ) * z) := by
  induction k generalizing z with
  | zero =>
    simp [trigPolyComplex_apply]
  | succ k ih =>
    rw [iteratedDeriv_succ, (funext ih : iteratedDeriv k (trigPolyComplex Λ a) = _)]
    have hderiv : HasDerivAt
        (fun w : ℂ ↦ ∑ j : Fin M, a j * (Complex.I * (Λ j : ℂ)) ^ k *
          Complex.exp (Complex.I * (Λ j : ℂ) * w))
        (∑ j : Fin M, a j * (Complex.I * (Λ j : ℂ)) ^ (k + 1) *
          Complex.exp (Complex.I * (Λ j : ℂ) * z)) z := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hexp := hasDerivAt_cexp_const_mul_complex (Complex.I * (Λ j : ℂ)) z
      convert hexp.const_mul (a j * (Complex.I * (Λ j : ℂ)) ^ k) using 1
      rw [pow_succ]
      ring
    exact hderiv.deriv

/-- Exact `k`-th complex iterated derivative of `Fourier.trigPolyComplex` at `0`. -/
theorem iteratedDeriv_trigPolyComplex_zero {M : ℕ} (Λ : Fin M → ℝ) (a : Fin M → ℂ) (k : ℕ) :
    iteratedDeriv k (trigPolyComplex Λ a) 0 =
      Complex.I ^ k * ∑ j : Fin M, a j * (Λ j : ℂ) ^ k := by
  rw [iteratedDeriv_trigPolyComplex, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_zero, Complex.exp_zero, mul_one, mul_pow]
  ring

/-- Exact `k`-th real iterated derivative of `Fourier.trigPoly` at any `t : ℝ`. -/
theorem iteratedDeriv_trigPoly {M : ℕ} (Λ : Fin M → ℝ) (a : Fin M → ℂ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (trigPoly Λ a) t =
      ∑ j : Fin M, a j * (Complex.I * (Λ j : ℂ)) ^ k *
        Complex.exp (Complex.I * (Λ j : ℂ) * (t : ℂ)) := by
  induction k generalizing t with
  | zero =>
    simp [trigPoly_apply]
  | succ k ih =>
    rw [iteratedDeriv_succ, (funext ih : iteratedDeriv k (trigPoly Λ a) = _)]
    have hderiv : HasDerivAt
        (fun s : ℝ ↦ ∑ j : Fin M, a j * (Complex.I * (Λ j : ℂ)) ^ k *
          Complex.exp (Complex.I * (Λ j : ℂ) * (s : ℂ)))
        (∑ j : Fin M, a j * (Complex.I * (Λ j : ℂ)) ^ (k + 1) *
          Complex.exp (Complex.I * (Λ j : ℂ) * (t : ℂ))) t := by
      refine HasDerivAt.fun_sum fun j _ ↦ ?_
      have hexp := hasDerivAt_cexp_const_mul_real (Complex.I * (Λ j : ℂ)) t
      convert hexp.const_mul (a j * (Complex.I * (Λ j : ℂ)) ^ k) using 1
      rw [pow_succ]
      ring
    exact hderiv.deriv

/-- Exact `k`-th real iterated derivative of `Fourier.trigPoly` at `0`. -/
theorem iteratedDeriv_trigPoly_zero {M : ℕ} (Λ : Fin M → ℝ) (a : Fin M → ℂ) (k : ℕ) :
    iteratedDeriv k (trigPoly Λ a) 0 =
      Complex.I ^ k * ∑ j : Fin M, a j * (Λ j : ℂ) ^ k := by
  rw [iteratedDeriv_trigPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one, mul_pow]
  ring

end TrigPoly

/-! ### Smooth order-of-vanishing factorization -/

section VanishingFactorization

private lemma iteratedDeriv_succ_ofReal_mul {G : ℝ → ℂ} (hG : ContDiff ℝ ∞ G) (m : ℕ) (t : ℝ) :
    iteratedDeriv (m + 1) (fun s : ℝ ↦ (s : ℂ) * G s) t =
      ((m + 1 : ℕ) : ℂ) * iteratedDeriv m G t + (t : ℂ) * iteratedDeriv (m + 1) G t := by
  have hofReal_fn : ∀ u : ℝ, HasDerivAt (fun s : ℝ ↦ (s : ℂ)) 1 u := fun u ↦
    (hasDerivAt_id (u : ℂ)).comp_ofReal
  induction m generalizing t with
  | zero =>
    rw [zero_add, iteratedDeriv_one, iteratedDeriv_zero, iteratedDeriv_one]
    have hGd : HasDerivAt G (deriv G t) t :=
      (hG.differentiable (by simp)).differentiableAt.hasDerivAt
    have hmul : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * G s) (1 * G t + (t : ℂ) * deriv G t) t :=
      (hofReal_fn t).mul hGd
    rw [hmul.deriv]
    simp
  | succ m ih =>
    rw [iteratedDeriv_succ (n := m + 1), (funext ih : iteratedDeriv (m + 1) _ = _)]
    have hGm : DifferentiableAt ℝ (iteratedDeriv m G) t :=
      (hG.differentiable_iteratedDeriv m
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top m))).differentiableAt
    have hGm1 : DifferentiableAt ℝ (iteratedDeriv (m + 1) G) t :=
      (hG.differentiable_iteratedDeriv (m + 1)
        (WithTop.coe_lt_coe.mpr (ENat.natCast_lt_top (m + 1)))).differentiableAt
    have hd1 : HasDerivAt (fun s : ℝ ↦ ((m + 1 : ℕ) : ℂ) * iteratedDeriv m G s)
        (((m + 1 : ℕ) : ℂ) * iteratedDeriv (m + 1) G t) t := by
      simpa [iteratedDeriv_succ] using hGm.hasDerivAt.const_mul ((m + 1 : ℕ) : ℂ)
    have hd2 : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * iteratedDeriv (m + 1) G s)
        (1 * iteratedDeriv (m + 1) G t + (t : ℂ) * iteratedDeriv (m + 2) G t) t := by
      rw [iteratedDeriv_succ (n := m + 1)]
      exact (hofReal_fn t).mul hGm1.hasDerivAt
    have hsum : HasDerivAt
        (fun s : ℝ ↦ ((m + 1 : ℕ) : ℂ) * iteratedDeriv m G s +
          (s : ℂ) * iteratedDeriv (m + 1) G s)
        (((m + 1 : ℕ) : ℂ) * iteratedDeriv (m + 1) G t +
          (1 * iteratedDeriv (m + 1) G t + (t : ℂ) * iteratedDeriv (m + 2) G t)) t :=
      hd1.add hd2
    rw [hsum.deriv]
    push_cast
    ring

private lemma exists_contDiff_eq_pow_mul_of_iteratedDeriv_eq_zero :
    ∀ (k : ℕ) {F : ℝ → ℂ}, ContDiff ℝ ∞ F → (∀ m < k, iteratedDeriv m F 0 = 0) →
      ∃ g : ℝ → ℂ, ContDiff ℝ ∞ g ∧ (∀ t : ℝ, F t = (t : ℂ) ^ k * g t) ∧
        (k.factorial : ℂ) * g 0 = iteratedDeriv k F 0
  | 0, F, hF, _ =>
    ⟨F, hF, fun t ↦ by simp, by simp⟩
  | k + 1, F, hF, hzero => by
    have hF0 : F 0 = 0 := by simpa using hzero 0 (Nat.zero_lt_succ k)
    have hF' : ContDiff ℝ ∞ (deriv F) := (contDiff_infty_iff_deriv.mp hF).2
    let G : ℝ → ℂ := fun t ↦ ∫ s in (0 : ℝ)..1, deriv F (t * s)
    have hG : ContDiff ℝ ∞ G := by
      have hcomp : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ deriv F (p.1 * p.2)) :=
        hF'.comp (contDiff_fst.mul contDiff_snd)
      exact hcomp.parametric_intervalIntegral
    have hFG : ∀ t : ℝ, F t = (t : ℂ) * G t := fun t ↦ by
      have hderiv : ∀ s ∈ uIcc (0 : ℝ) 1,
          HasDerivAt (fun u : ℝ ↦ F (t * u)) (t • deriv F (t * s)) s := fun s _ ↦ by
        have h1 : HasDerivAt F (deriv F (t * s)) (t * s) :=
          (hF.differentiable (by simp)).differentiableAt.hasDerivAt
        have h2 : HasDerivAt (fun u : ℝ ↦ t * u) t s := by
          simpa [mul_one] using (hasDerivAt_id s).const_mul t
        exact h1.scomp s h2
      have hcont_int : Continuous (fun s : ℝ ↦ t • deriv F (t * s)) := by
        have hF'_cont : Continuous (deriv F) := hF'.continuous
        fun_prop
      have hint : IntervalIntegrable (fun s : ℝ ↦ t • deriv F (t * s)) volume 0 1 :=
        hcont_int.intervalIntegrable 0 1
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
      rw [mul_one, mul_zero, hF0, sub_zero] at hftc
      rw [← hftc, intervalIntegral.integral_smul, Complex.real_smul]
    have hFG_deriv : ∀ m : ℕ,
        iteratedDeriv (m + 1) F 0 = ((m + 1 : ℕ) : ℂ) * iteratedDeriv m G 0 := fun m ↦ by
      rw [(funext hFG : F = fun s : ℝ ↦ (s : ℂ) * G s), iteratedDeriv_succ_ofReal_mul hG m 0,
        Complex.ofReal_zero, zero_mul, add_zero]
    have hG_zero : ∀ m < k, iteratedDeriv m G 0 = 0 := fun m hm ↦ by
      have hm1 : iteratedDeriv (m + 1) F 0 = 0 := hzero (m + 1) (Nat.succ_lt_succ hm)
      rw [hFG_deriv m] at hm1
      have hne : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      exact (mul_eq_zero.mp hm1).resolve_left hne
    obtain ⟨g, hg, hGg, hg0⟩ :=
      exists_contDiff_eq_pow_mul_of_iteratedDeriv_eq_zero k hG hG_zero
    refine ⟨g, hg, fun t ↦ ?_, ?_⟩
    · rw [hFG t, hGg t, pow_succ', mul_assoc]
    · rw [hFG_deriv k, ← hg0, Nat.factorial_succ, Nat.cast_mul, mul_assoc]

/-- Smooth order-of-vanishing factorization: if `F : ℝ → ℂ` is `C^∞` and its iterated derivatives
of order `< k` vanish at `0`, then `F t = t^k * g t` for a continuous function `g : ℝ → ℂ`
satisfying `k! * g 0 = iteratedDeriv k F 0`. -/
theorem exists_continuous_eq_pow_mul_of_iteratedDeriv_eq_zero {F : ℝ → ℂ} {k : ℕ}
    (hF : ContDiff ℝ ∞ F) (hzero : ∀ m < k, iteratedDeriv m F 0 = 0) :
    ∃ g : ℝ → ℂ, Continuous g ∧ (∀ t : ℝ, F t = (t : ℂ) ^ k * g t) ∧
      (k.factorial : ℂ) * g 0 = iteratedDeriv k F 0 := by
  obtain ⟨g, hg, hFg, hg0⟩ := exists_contDiff_eq_pow_mul_of_iteratedDeriv_eq_zero k hF hzero
  exact ⟨g, hg.continuous, hFg, hg0⟩

end VanishingFactorization

/-! ### Vandermonde zero-multiplicity bound and $L^2(0, 1)$ blow-up -/

section VandermondeBlowUp

/-- A nonzero trigonometric polynomial `Fourier.trigPoly Λ a` with pairwise distinct frequencies
cannot have all its first `M` derivatives at `0` equal to `0`. -/
theorem not_forall_iteratedDeriv_trigPoly_zero_eq_zero {M : ℕ} {Λ : Fin M → ℝ} {a : Fin M → ℂ}
    (hΛ : Function.Injective Λ) (ha : a ≠ 0) :
    ¬ (∀ k : Fin M, iteratedDeriv (k : ℕ) (trigPoly Λ a) 0 = 0) := by
  intro hall
  apply ha
  have hinj : Function.Injective (fun j : Fin M ↦ (Λ j : ℂ)) :=
    Complex.ofReal_injective.comp hΛ
  refine Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hinj fun k ↦ ?_
  have hk := hall k
  rw [iteratedDeriv_trigPoly_zero] at hk
  exact (mul_eq_zero.mp hk).resolve_left (pow_ne_zero (k : ℕ) Complex.I_ne_zero)

/-- Every nonzero trigonometric polynomial `Fourier.trigPoly Λ a` with pairwise distinct
frequencies factors on `ℝ` as `t^k * g t` for some `k < M` and continuous `g : ℝ → ℂ` with
`g 0 ≠ 0`. -/
theorem exists_lt_continuous_trigPoly_eq_pow_mul {M : ℕ} {Λ : Fin M → ℝ} {a : Fin M → ℂ}
    (hΛ : Function.Injective Λ) (ha : a ≠ 0) :
    ∃ k < M, ∃ g : ℝ → ℂ, Continuous g ∧ g 0 ≠ 0 ∧
      ∀ t : ℝ, trigPoly Λ a t = (t : ℂ) ^ k * g t := by
  classical
  have hnot := not_forall_iteratedDeriv_trigPoly_zero_eq_zero hΛ ha
  push Not at hnot
  obtain ⟨k₀, hk₀⟩ := hnot
  have hex : ∃ n : ℕ, iteratedDeriv n (trigPoly Λ a) 0 ≠ 0 := ⟨k₀.1, hk₀⟩
  let k : ℕ := Nat.find hex
  have hk_lt : k < M := lt_of_le_of_lt (Nat.find_min' hex hk₀) k₀.isLt
  have hk_ne : iteratedDeriv k (trigPoly Λ a) 0 ≠ 0 := Nat.find_spec hex
  have hzero : ∀ m < k, iteratedDeriv m (trigPoly Λ a) 0 = 0 := fun m hm ↦
    not_not.mp (Nat.find_min hex hm)
  obtain ⟨g, hg_cont, hg_eq, hg0⟩ :=
    exists_continuous_eq_pow_mul_of_iteratedDeriv_eq_zero (contDiff_trigPoly Λ a) hzero
  have hg0_ne : g 0 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hg0
    exact hk_ne hg0.symm
  exact ⟨k, hk_lt, g, hg_cont, hg0_ne, hg_eq⟩

/-- Singular-power $L^2(0, 1)$ blow-up: for $k < M$ and $\alpha \ge M - 1/2$, no function
$h \in L^2(0, 1)$ can satisfy $t^\alpha h(t) = t^k g(t)$ almost everywhere on $(0, 1)$ when
$g : \mathbb{R} \to \mathbb{C}$ is continuous with $g(0) \neq 0$. -/
theorem not_ae_eq_pow_mul_of_memLp_two {M k : ℕ} {α : ℝ} {g : ℝ → ℂ}
    (h : Lp ℂ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hk : k < M) (hα : (M : ℝ) - 1 / 2 ≤ α) (hg : Continuous g) (hg0 : g 0 ≠ 0)
    (hae : (fun t : ℝ ↦ ((t ^ α : ℝ) : ℂ) * h t) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ (t : ℂ) ^ k * g t) :
    False := by
  have hg0_pos : 0 < ‖g 0‖ := norm_pos_iff.mpr hg0
  let ε : ℝ := ‖g 0‖ / 2
  have hε_pos : 0 < ε := half_pos hg0_pos
  have hnhds : {t : ℝ | ε < ‖g t‖} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_lt continuous_const hg.norm).mem_nhds (half_lt_self hg0_pos)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hsub : Ioo (0 : ℝ) δ ⊆ Ioo (0 : ℝ) 1 := Ioo_subset_Ioo_right hδ_lt_one.le
  have hg_lb : ∀ t ∈ Ioo (0 : ℝ) δ, ε ≤ ‖g t‖ := fun t ht ↦ by
    have hdist : dist t 0 < r := by
      rw [Real.dist_0_eq_abs, abs_of_pos ht.1]
      exact lt_of_lt_of_le ht.2 ((min_le_left _ _).trans (half_le_self hr_pos.le))
    exact (hr_sub hdist).le
  have hint_h_01 : IntegrableOn (fun t : ℝ ↦ ‖h t‖ ^ 2) (Ioo (0 : ℝ) 1) volume :=
    (Lp.memLp h).integrable_norm_pow two_ne_zero
  have hint_h_δ : IntegrableOn (fun t : ℝ ↦ ‖h t‖ ^ 2) (Ioo (0 : ℝ) δ) volume :=
    hint_h_01.mono_set hsub
  have hae_δ : (fun t : ℝ ↦ ((t ^ α : ℝ) : ℂ) * h t) =ᵐ[volume.restrict (Ioo (0 : ℝ) δ)]
      fun t : ℝ ↦ (t : ℂ) ^ k * g t :=
    ae_restrict_of_ae_restrict_of_subset hsub hae
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ ε ^ 2 * t ^ (2 * (k : ℝ) - 2 * α))
      (volume.restrict (Ioo (0 : ℝ) δ)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine continuousOn_const.mul (ContinuousOn.rpow_const continuousOn_id fun t ht ↦ ?_)
    exact Or.inl ht.1.ne'
  have hdom : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) δ),
      ‖ε ^ 2 * t ^ (2 * (k : ℝ) - 2 * α)‖ ≤ ‖h t‖ ^ 2 := by
    filter_upwards [hae_δ, self_mem_ae_restrict measurableSet_Ioo] with t hteq ht
    have ht_pos : 0 < t := ht.1
    have hnorm_eq : t ^ α * ‖h t‖ = t ^ (k : ℝ) * ‖g t‖ := by
      have hn := congr_arg norm hteq
      simp only [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs] at hn
      rw [abs_of_pos (Real.rpow_pos_of_pos ht_pos α), abs_of_pos ht_pos,
        ← Real.rpow_natCast] at hn
      exact hn
    have hsq_eq : t ^ (2 * α) * ‖h t‖ ^ 2 = t ^ (2 * (k : ℝ)) * ‖g t‖ ^ 2 := by
      have hsq : (t ^ α * ‖h t‖) ^ 2 = (t ^ (k : ℝ) * ‖g t‖) ^ 2 :=
        congr_arg (fun x : ℝ ↦ x ^ 2) hnorm_eq
      rw [mul_pow, mul_pow, ← Real.rpow_natCast (t ^ α) 2, ← Real.rpow_mul ht_pos.le,
        ← Real.rpow_natCast (t ^ (k : ℝ)) 2, ← Real.rpow_mul ht_pos.le] at hsq
      push_cast at hsq
      simpa [mul_comm (2 : ℝ)] using hsq
    have h_solve : ‖h t‖ ^ 2 = t ^ (2 * (k : ℝ) - 2 * α) * ‖g t‖ ^ 2 := by
      have hm : t ^ (-(2 * α)) * (t ^ (2 * α) * ‖h t‖ ^ 2) =
          t ^ (-(2 * α)) * (t ^ (2 * (k : ℝ)) * ‖g t‖ ^ 2) :=
        congr_arg (fun x : ℝ ↦ t ^ (-(2 * α)) * x) hsq_eq
      rw [← mul_assoc, ← Real.rpow_add ht_pos, neg_add_cancel, Real.rpow_zero, one_mul,
        ← mul_assoc, ← Real.rpow_add ht_pos] at hm
      rwa [show -(2 * α) + 2 * (k : ℝ) = 2 * (k : ℝ) - 2 * α by ring] at hm
    have hrpow_nn : 0 ≤ t ^ (2 * (k : ℝ) - 2 * α) := Real.rpow_nonneg ht_pos.le _
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg ε) hrpow_nn), h_solve, mul_comm]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hε_pos.le (hg_lb t ht) 2) hrpow_nn
  have hint_rpow_mul :
      IntegrableOn (fun t : ℝ ↦ ε ^ 2 * t ^ (2 * (k : ℝ) - 2 * α)) (Ioo (0 : ℝ) δ) volume :=
    Integrable.mono' hint_h_δ hmeas hdom
  have hint_rpow :
      IntegrableOn (fun t : ℝ ↦ t ^ (2 * (k : ℝ) - 2 * α)) (Ioo (0 : ℝ) δ) volume := by
    have hε2_ne : ε ^ 2 ≠ 0 := pow_ne_zero 2 hε_pos.ne'
    have hc := hint_rpow_mul.const_mul (ε ^ 2)⁻¹
    simpa [IntegrableOn, inv_mul_cancel_left₀ hε2_ne] using hc
  have hexp_gt : -1 < 2 * (k : ℝ) - 2 * α :=
    (intervalIntegral.integrableOn_Ioo_rpow_iff hδ_pos).mp hint_rpow
  have hkM : (k : ℝ) + 1 ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hk
  linarith

/-- Nonexistence of a nonzero trigonometric polynomial representation of $t^\alpha h(t)$ on $(0, 1)$
for $h \in L^2(0, 1)$, pairwise distinct frequencies $\Lambda : \mathrm{Fin}\,M \to \mathbb{R}$,
nonzero coefficients $a \neq 0$, and $\alpha \ge M - 1/2$. -/
theorem not_ae_eq_trigPoly_of_memLp_two {M : ℕ} {Λ : Fin M → ℝ} {a : Fin M → ℂ} {α : ℝ}
    (h : Lp ℂ 2 (volume.restrict (Ioo (0 : ℝ) 1)))
    (hΛ : Function.Injective Λ) (ha : a ≠ 0) (hα : (M : ℝ) - 1 / 2 ≤ α)
    (hae : (fun t : ℝ ↦ ((t ^ α : ℝ) : ℂ) * h t) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      trigPoly Λ a) :
    False := by
  obtain ⟨k, hk, g, hg, hg0, htrig⟩ := exists_lt_continuous_trigPoly_eq_pow_mul hΛ ha
  refine not_ae_eq_pow_mul_of_memLp_two h hk hα hg hg0 ?_
  filter_upwards [hae] with t ht
  exact ht.trans (htrig t)

end VandermondeBlowUp

/-! ### Vandermonde interpolation and biorthogonal numerator -/

section VandermondeInterpolation

/-- Negated Lagrange-Vandermonde interpolation coefficients
$a_j(\mu) = -\prod_{i \neq j} \frac{\mu - \Lambda_i}{\Lambda_j - \Lambda_i}$ solving the
transposed Vandermonde system $(\mathrm{vandermonde}\,\Lambda)^T a(\mu) = (-\mu^k)_{k=0}^{M-1}$. -/
def vandermondeInterpCoeff {M : ℕ} (Λ : Fin M → ℝ) (μ : ℝ) : Fin M → ℝ :=
  fun j ↦ -∏ i ∈ Finset.univ.erase j, (μ - Λ i) / (Λ j - Λ i)

/-- Definitional equality for `Fourier.vandermondeInterpCoeff`. -/
theorem vandermondeInterpCoeff_def {M : ℕ} (Λ : Fin M → ℝ) (μ : ℝ) :
    vandermondeInterpCoeff Λ μ =
      fun j ↦ -∏ i ∈ Finset.univ.erase j, (μ - Λ i) / (Λ j - Λ i) := by
  rfl

@[simp, grind =]
theorem vandermondeInterpCoeff_apply {M : ℕ} (Λ : Fin M → ℝ) (μ : ℝ) (j : Fin M) :
    vandermondeInterpCoeff Λ μ j =
      -∏ i ∈ Finset.univ.erase j, (μ - Λ i) / (Λ j - Λ i) := by
  rfl

private lemma eval_lagrange_basis_eq_neg_vandermondeInterpCoeff {M : ℕ} (Λ : Fin M → ℝ)
    (μ : ℝ) (j : Fin M) :
    (Lagrange.basis Finset.univ Λ j).eval μ = -vandermondeInterpCoeff Λ μ j := by
  rw [Lagrange.basis, vandermondeInterpCoeff_apply, neg_neg, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  simp [Lagrange.basisDivisor, div_eq_inv_mul]

/-- Transposed Vandermonde linear system satisfied by `Fourier.vandermondeInterpCoeff`:
$(\mathrm{vandermonde}\,\Lambda)^T a(\mu) = (-\mu^k)_{k \in \mathrm{Fin}\,M}$ whenever $\Lambda$
is injective. -/
theorem mulVec_transpose_vandermonde_vandermondeInterpCoeff {M : ℕ} {Λ : Fin M → ℝ}
    (hΛ : Function.Injective Λ) (μ : ℝ) :
    (Matrix.vandermonde Λ)ᵀ.mulVec (vandermondeInterpCoeff Λ μ) =
      fun k : Fin M ↦ -μ ^ (k : ℕ) := by
  ext k
  have hdeg : ((X : ℝ[X]) ^ (k : ℕ)).degree < ↑(Finset.univ : Finset (Fin M)).card := by
    rw [Polynomial.degree_X_pow, Finset.card_fin]
    exact_mod_cast k.isLt
  have hinterp := Lagrange.eq_interpolate (s := Finset.univ) hΛ.injOn hdeg
  have heval := congr_arg (Polynomial.eval μ) hinterp
  simp only [Lagrange.interpolate_apply, Polynomial.eval_pow, Polynomial.eval_X,
    Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
    eval_lagrange_basis_eq_neg_vandermondeInterpCoeff] at heval
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply]
  have hneg : ∑ j : Fin M, Λ j ^ (k : ℕ) * -vandermondeInterpCoeff Λ μ j =
      -∑ j : Fin M, Λ j ^ (k : ℕ) * vandermondeInterpCoeff Λ μ j := by
    simp [mul_neg, Finset.sum_neg_distrib]
  linarith [hneg]

/-- Inverse-matrix representation of `Fourier.vandermondeInterpCoeff` in terms of
$((\mathrm{vandermonde}\,\Lambda)^T)^{-1}$ when $\Lambda$ is injective. -/
theorem vandermondeInterpCoeff_eq_inv_mulVec {M : ℕ} {Λ : Fin M → ℝ}
    (hΛ : Function.Injective Λ) (μ : ℝ) :
    vandermondeInterpCoeff Λ μ =
      ((Matrix.vandermonde Λ)ᵀ)⁻¹.mulVec (fun k : Fin M ↦ -μ ^ (k : ℕ)) := by
  have hdet : IsUnit ((Matrix.vandermonde Λ)ᵀ).det := by
    rw [Matrix.det_transpose]
    exact (Matrix.det_vandermonde_ne_zero_iff.mpr hΛ).isUnit
  rw [← mulVec_transpose_vandermonde_vandermondeInterpCoeff hΛ μ, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Classical adjugate representation of `Fourier.vandermondeInterpCoeff` in terms of
$(\det (\mathrm{vandermonde}\,\Lambda)^T)^{-1} \mathrm{adj}((\mathrm{vandermonde}\,\Lambda)^T)$
when $\Lambda$ is injective. -/
theorem vandermondeInterpCoeff_eq_inv_det_smul_adjugate_mulVec {M : ℕ} {Λ : Fin M → ℝ}
    (hΛ : Function.Injective Λ) (μ : ℝ) :
    vandermondeInterpCoeff Λ μ =
      ((Matrix.vandermonde Λ)ᵀ.det)⁻¹ •
        (Matrix.adjugate (Matrix.vandermonde Λ)ᵀ).mulVec (fun k : Fin M ↦ -μ ^ (k : ℕ)) := by
  rw [vandermondeInterpCoeff_eq_inv_mulVec hΛ μ, Matrix.inv_def, Ring.inverse_eq_inv',
    Matrix.smul_mulVec]

/-- Real-variable trigonometric polynomial numerator
$f_\mu(t) = e^{i \mu t} + \sum_{j=1}^M a_j(\mu) e^{i \Lambda_j t}$ built from
`Fourier.vandermondeInterpCoeff`. -/
def interpTrigPoly {M : ℕ} (Λ : Fin M → ℝ) (μ : ℝ) (t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)) +
    trigPoly Λ (fun j ↦ (vandermondeInterpCoeff Λ μ j : ℂ)) t

/-- Definitional equality for `Fourier.interpTrigPoly`. -/
theorem interpTrigPoly_def {M : ℕ} (Λ : Fin M → ℝ) (μ : ℝ) :
    interpTrigPoly Λ μ = fun t : ℝ ↦
      Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)) +
        trigPoly Λ (fun j ↦ (vandermondeInterpCoeff Λ μ j : ℂ)) t := by
  rfl

@[simp, grind =]
theorem interpTrigPoly_apply {M : ℕ} (Λ : Fin M → ℝ) (μ : ℝ) (t : ℝ) :
    interpTrigPoly Λ μ t =
      Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ)) +
        trigPoly Λ (fun j ↦ (vandermondeInterpCoeff Λ μ j : ℂ)) t := by
  rfl

/-- Entire analytic extension $f_\mu(z) = e^{i \mu z} + \sum_{j=1}^M a_j(\mu) e^{i \Lambda_j z}$
of `Fourier.interpTrigPoly` to $\mathbb{C}$. -/
def interpTrigPolyComplex {M : ℕ} (Λ : Fin M → ℝ) (μ : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * (μ : ℂ) * z) +
    trigPolyComplex Λ (fun j ↦ (vandermondeInterpCoeff Λ μ j : ℂ)) z

/-- Definitional equality for `Fourier.interpTrigPolyComplex`. -/
theorem interpTrigPolyComplex_def {M : ℕ} (Λ : Fin M → ℝ) (μ : ℝ) :
    interpTrigPolyComplex Λ μ = fun z : ℂ ↦
      Complex.exp (Complex.I * (μ : ℂ) * z) +
        trigPolyComplex Λ (fun j ↦ (vandermondeInterpCoeff Λ μ j : ℂ)) z := by
  rfl

@[simp, grind =]
theorem interpTrigPolyComplex_apply {M : ℕ} (Λ : Fin M → ℝ) (μ : ℝ) (z : ℂ) :
    interpTrigPolyComplex Λ μ z =
      Complex.exp (Complex.I * (μ : ℂ) * z) +
        trigPolyComplex Λ (fun j ↦ (vandermondeInterpCoeff Λ μ j : ℂ)) z := by
  rfl

/-- Restricting `Fourier.interpTrigPolyComplex` to real arguments recovers
`Fourier.interpTrigPoly`. -/
theorem interpTrigPolyComplex_ofReal {M : ℕ} (Λ : Fin M → ℝ) (μ : ℝ) (t : ℝ) :
    interpTrigPolyComplex Λ μ (t : ℂ) = interpTrigPoly Λ μ t := by
  rfl

/-- The complex interpolating trigonometric polynomial `Fourier.interpTrigPolyComplex` is entire. -/
theorem differentiable_interpTrigPolyComplex {M : ℕ} (Λ : Fin M → ℝ) (μ : ℝ) :
    Differentiable ℂ (interpTrigPolyComplex Λ μ) := by
  rw [interpTrigPolyComplex_def]
  exact (by fun_prop : Differentiable ℂ fun z : ℂ ↦ Complex.exp (Complex.I * (μ : ℂ) * z)).add
    (differentiable_trigPolyComplex Λ _)

/-- Smoothness (`C^∞` over `ℝ`) of `Fourier.interpTrigPoly`. -/
theorem contDiff_interpTrigPoly {M : ℕ} (Λ : Fin M → ℝ) (μ : ℝ) :
    ContDiff ℝ ∞ (interpTrigPoly Λ μ) := by
  rw [interpTrigPoly_def]
  exact (contDiff_cexp_const_mul_real (Complex.I * (μ : ℂ))).add (contDiff_trigPoly Λ _)

/-- Continuity of `Fourier.interpTrigPoly` on `ℝ`. -/
theorem continuous_interpTrigPoly {M : ℕ} (Λ : Fin M → ℝ) (μ : ℝ) :
    Continuous (interpTrigPoly Λ μ) :=
  (contDiff_interpTrigPoly Λ μ).continuous

private lemma iteratedDeriv_cexp_I_mul_zero_real (μ : ℝ) (k : ℕ) :
    iteratedDeriv k (fun t : ℝ ↦ Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ))) 0 =
      Complex.I ^ k * (μ : ℂ) ^ k := by
  have h1 : (fun t : ℝ ↦ Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ))) =
      trigPoly (fun _ : Fin 1 ↦ μ) (fun _ ↦ 1) := by
    ext t
    simp [trigPoly_apply]
  rw [h1, iteratedDeriv_trigPoly_zero]
  simp

private lemma iteratedDeriv_cexp_I_mul_zero_complex (μ : ℝ) (k : ℕ) :
    iteratedDeriv k (fun z : ℂ ↦ Complex.exp (Complex.I * (μ : ℂ) * z)) 0 =
      Complex.I ^ k * (μ : ℂ) ^ k := by
  have h1 : (fun z : ℂ ↦ Complex.exp (Complex.I * (μ : ℂ) * z)) =
      trigPolyComplex (fun _ : Fin 1 ↦ μ) (fun _ ↦ 1) := by
    ext z
    simp [trigPolyComplex_apply]
  rw [h1, iteratedDeriv_trigPolyComplex_zero]
  simp

/-- When $\Lambda$ is injective, all complex iterated derivatives of `Fourier.interpTrigPolyComplex`
of order $< M$ vanish at $0$. -/
theorem iteratedDeriv_interpTrigPolyComplex_zero_eq_zero {M : ℕ} {Λ : Fin M → ℝ}
    (hΛ : Function.Injective Λ) (μ : ℝ) {k : ℕ} (hk : k < M) :
    iteratedDeriv k (interpTrigPolyComplex Λ μ) 0 = 0 := by
  have hc1 : ContDiffAt ℂ k (fun z : ℂ ↦ Complex.exp (Complex.I * (μ : ℂ) * z)) 0 :=
    ((by fun_prop : ContDiff ℂ ∞ fun z : ℂ ↦
      Complex.exp (Complex.I * (μ : ℂ) * z)).contDiffAt).of_le (by simp)
  have hc2 : ContDiffAt ℂ k
      (trigPolyComplex Λ (fun j ↦ (vandermondeInterpCoeff Λ μ j : ℂ))) 0 :=
    ((contDiff_trigPolyComplex Λ _).contDiffAt).of_le (by simp)
  rw [interpTrigPolyComplex_def, iteratedDeriv_fun_add hc1 hc2,
    iteratedDeriv_cexp_I_mul_zero_complex, iteratedDeriv_trigPolyComplex_zero]
  have hrow := congr_fun (mulVec_transpose_vandermonde_vandermondeInterpCoeff hΛ μ) ⟨k, hk⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply] at hrow
  have hrowC : ∑ j : Fin M, (vandermondeInterpCoeff Λ μ j : ℂ) * (Λ j : ℂ) ^ k = -(μ : ℂ) ^ k := by
    have hcast := congr_arg (fun r : ℝ ↦ (r : ℂ)) hrow
    push_cast at hcast
    simpa [mul_comm] using hcast
  rw [hrowC]
  ring

/-- When $\Lambda$ is injective, all real iterated derivatives of `Fourier.interpTrigPoly`
of order $< M$ vanish at $0$. -/
theorem iteratedDeriv_interpTrigPoly_zero_eq_zero {M : ℕ} {Λ : Fin M → ℝ}
    (hΛ : Function.Injective Λ) (μ : ℝ) :
    ∀ k < M, iteratedDeriv k (interpTrigPoly Λ μ) 0 = 0 := by
  intro k hk
  have hc1 : ContDiffAt ℝ k (fun t : ℝ ↦ Complex.exp (Complex.I * (μ : ℂ) * (t : ℂ))) 0 :=
    ((contDiff_cexp_const_mul_real (Complex.I * (μ : ℂ))).contDiffAt).of_le (by simp)
  have hc2 : ContDiffAt ℝ k (trigPoly Λ (fun j ↦ (vandermondeInterpCoeff Λ μ j : ℂ))) 0 :=
    ((contDiff_trigPoly Λ _).contDiffAt).of_le (by simp)
  rw [interpTrigPoly_def, iteratedDeriv_fun_add hc1 hc2,
    iteratedDeriv_cexp_I_mul_zero_real, iteratedDeriv_trigPoly_zero]
  have hrow := congr_fun (mulVec_transpose_vandermonde_vandermondeInterpCoeff hΛ μ) ⟨k, hk⟩
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply] at hrow
  have hrowC : ∑ j : Fin M, (vandermondeInterpCoeff Λ μ j : ℂ) * (Λ j : ℂ) ^ k = -(μ : ℂ) ^ k := by
    have hcast := congr_arg (fun r : ℝ ↦ (r : ℂ)) hrow
    push_cast at hcast
    simpa [mul_comm] using hcast
  rw [hrowC]
  ring

/-- Order-$M$ factorization of `Fourier.interpTrigPoly`: when $\Lambda$ is injective,
$f_\mu(t) = t^M g(t)$ on $\mathbb{R}$ for some continuous function $g : \mathbb{R} \to \mathbb{C}$.
-/
theorem exists_continuous_interpTrigPoly_eq_pow_mul {M : ℕ} {Λ : Fin M → ℝ}
    (hΛ : Function.Injective Λ) (μ : ℝ) :
    ∃ g : ℝ → ℂ, Continuous g ∧ ∀ t : ℝ, interpTrigPoly Λ μ t = (t : ℂ) ^ M * g t := by
  obtain ⟨g, hg, hfg, _⟩ := exists_continuous_eq_pow_mul_of_iteratedDeriv_eq_zero
    (contDiff_interpTrigPoly Λ μ) (iteratedDeriv_interpTrigPoly_zero_eq_zero hΛ μ)
  exact ⟨g, hg, hfg⟩

private lemma memLp_two_rpow_neg_mul_of_eq_pow_mul {F g : ℝ → ℂ} {k : ℕ} {α : ℝ}
    (hg : Continuous g) (hFg : ∀ t : ℝ, F t = (t : ℂ) ^ k * g t)
    (hα : α < (k : ℝ) + 1 / 2) :
    MemLp (fun t : ℝ ↦ ((t ^ (-α) : ℝ) : ℂ) * F t) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hF_cont : Continuous F := by
    rw [(funext hFg : F = fun t : ℝ ↦ (t : ℂ) ^ k * g t)]
    exact (Complex.continuous_ofReal.pow k).mul hg
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ ((t ^ (-α) : ℝ) : ℂ) * F t)
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioo
    refine (Complex.continuous_ofReal.comp_continuousOn ?_).mul hF_cont.continuousOn
    exact ContinuousOn.rpow_const continuousOn_id fun t ht ↦ Or.inl ht.1.ne'
  rw [memLp_two_iff_integrable_sq_norm hmeas]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc (0 : ℝ) 1) hg.continuousOn
  let B : ℝ := max C 0
  have hexp : -1 < 2 * ((k : ℝ) - α) := by linarith
  have hint_rpow :
      IntegrableOn (fun t : ℝ ↦ B ^ 2 * t ^ (2 * ((k : ℝ) - α))) (Ioo (0 : ℝ) 1) volume :=
    ((intervalIntegral.integrableOn_Ioo_rpow_iff zero_lt_one).mpr hexp).const_mul (B ^ 2)
  refine Integrable.mono' hint_rpow (hmeas.norm.pow 2) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
  have ht_pos : 0 < t := ht.1
  have hg_le : ‖g t‖ ≤ B := (hC t ⟨ht.1.le, ht.2.le⟩).trans (le_max_left C 0)
  have hnorm_le : ‖((t ^ (-α) : ℝ) : ℂ) * F t‖ ≤ B * t ^ ((k : ℝ) - α) := by
    rw [hFg t, norm_mul, norm_mul, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos ht_pos (-α)),
      abs_of_pos ht_pos, ← Real.rpow_natCast, ← mul_assoc, ← Real.rpow_add ht_pos]
    have hexp_eq : -α + (k : ℝ) = (k : ℝ) - α := by ring
    rw [hexp_eq, mul_comm (t ^ ((k : ℝ) - α))]
    exact mul_le_mul_of_nonneg_right hg_le (Real.rpow_nonneg ht_pos.le _)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  calc
    ‖((t ^ (-α) : ℝ) : ℂ) * F t‖ ^ 2 ≤ (B * t ^ ((k : ℝ) - α)) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    _ = B ^ 2 * t ^ (2 * ((k : ℝ) - α)) := by
      rw [mul_pow, ← Real.rpow_natCast (t ^ ((k : ℝ) - α)) 2, ← Real.rpow_mul ht_pos.le]
      push_cast
      rw [mul_comm ((k : ℝ) - α) 2]

/-- Square-integrability on $(0, 1)$ of the biorthogonal weight $t^{-\alpha} f_\mu(t)$ whenever
$\Lambda$ is injective and $\alpha < M + 1/2$. -/
theorem memLp_rpow_neg_mul_interpTrigPoly {M : ℕ} {Λ : Fin M → ℝ}
    (hΛ : Function.Injective Λ) (μ : ℝ) {α : ℝ} (hα : α < (M : ℝ) + 1 / 2) :
    MemLp (fun t : ℝ ↦ ((t ^ (-α) : ℝ) : ℂ) * interpTrigPoly Λ μ t) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) := by
  obtain ⟨g, hg, hfg⟩ := exists_continuous_interpTrigPoly_eq_pow_mul hΛ μ
  exact memLp_two_rpow_neg_mul_of_eq_pow_mul hg hfg hα

end VandermondeInterpolation

/-! ### Degree-`(M - 1)` completeness-necessity witness -/

section NecessityWitness

/-- For $M > 0$ and pairwise distinct real frequencies $\Lambda : \mathrm{Fin}\,M \to \mathbb{R}$,
there exists a nonzero real coefficient vector $a : \mathrm{Fin}\,M \to \mathbb{R}$ whose
trigonometric polynomial $H(t) = \sum_{j=1}^M a_j e^{i \Lambda_j t}$ vanishes to exact order
$M - 1$ at $0$ ($H(t) = t^{M-1} g(t)$ with $g$ continuous and $g(0) \neq 0$), so that for every
$\alpha < M - 1/2$, $t^{-\alpha} H(t)$ defines a nonzero element of $L^2(0, 1)$. -/
theorem exists_real_coeff_trigPoly_vanish_pred {M : ℕ} {Λ : Fin M → ℝ}
    (hM : 0 < M) (hΛ : Function.Injective Λ) :
    ∃ a : Fin M → ℝ, a ≠ 0 ∧
      (∃ g : ℝ → ℂ, Continuous g ∧ g 0 ≠ 0 ∧
        ∀ t : ℝ, trigPoly Λ (fun j ↦ (a j : ℂ)) t = (t : ℂ) ^ (M - 1) * g t) ∧
      ∀ α : ℝ, α < (M : ℝ) - 1 / 2 →
        ∃ hw : MemLp
            (fun t : ℝ ↦ ((t ^ (-α) : ℝ) : ℂ) * trigPoly Λ (fun j ↦ (a j : ℂ)) t) 2
            (volume.restrict (Ioo (0 : ℝ) 1)),
          hw.toLp (fun t : ℝ ↦ ((t ^ (-α) : ℝ) : ℂ) * trigPoly Λ (fun j ↦ (a j : ℂ)) t) ≠ 0 := by
  let V : Matrix (Fin M) (Fin M) ℝ := (Matrix.vandermonde Λ)ᵀ
  have hVdet : IsUnit V.det := by
    dsimp only [V]
    rw [Matrix.det_transpose]
    exact (Matrix.det_vandermonde_ne_zero_iff.mpr hΛ).isUnit
  let b : Fin M → ℝ := fun k ↦ if (k : ℕ) = M - 1 then 1 else 0
  let a : Fin M → ℝ := V⁻¹.mulVec b
  have hVa : V.mulVec a = b := by
    dsimp only [a]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv V hVdet, Matrix.one_mulVec]
  have ha_ne : a ≠ 0 := by
    intro ha0
    let kLast : Fin M := ⟨M - 1, Nat.sub_lt hM zero_lt_one⟩
    have hk := congr_fun hVa kLast
    rw [ha0, Matrix.mulVec_zero] at hk
    simp [b, kLast] at hk
  let H : ℝ → ℂ := trigPoly Λ (fun j ↦ (a j : ℂ))
  have hH_deriv : ∀ k < M,
      iteratedDeriv k H 0 = if k = M - 1 then Complex.I ^ (M - 1) else 0 := by
    intro k hk
    dsimp only [H]
    rw [iteratedDeriv_trigPoly_zero]
    have hrow := congr_fun hVa ⟨k, hk⟩
    simp only [V, b, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
      Matrix.vandermonde_apply] at hrow
    have hrowC : ∑ j : Fin M, (a j : ℂ) * (Λ j : ℂ) ^ k =
        if k = M - 1 then (1 : ℂ) else 0 := by
      have hcast := congr_arg (fun r : ℝ ↦ (r : ℂ)) hrow
      split_ifs at hcast ⊢ <;>
        (push_cast at hcast; simpa [mul_comm] using hcast)
    rw [hrowC]
    split_ifs with hkM
    · subst hkM
      simp
    · simp
  have hH_zero : ∀ m < M - 1, iteratedDeriv m H 0 = 0 := by
    intro m hm
    rw [hH_deriv m (lt_of_lt_of_le hm (Nat.sub_le M 1))]
    simp [hm.ne]
  obtain ⟨g, hg_cont, hHg, hg0⟩ :=
    exists_continuous_eq_pow_mul_of_iteratedDeriv_eq_zero (contDiff_trigPoly Λ _) hH_zero
  have hg0_ne : g 0 ≠ 0 := by
    intro hg0_eq
    have hM1 : iteratedDeriv (M - 1) H 0 = Complex.I ^ (M - 1) := by
      rw [hH_deriv (M - 1) (Nat.sub_lt hM zero_lt_one)]
      simp
    rw [hg0_eq, mul_zero, hM1] at hg0
    exact pow_ne_zero (M - 1) Complex.I_ne_zero hg0.symm
  refine ⟨a, ha_ne, ⟨g, hg_cont, hg0_ne, hHg⟩, fun α hα ↦ ?_⟩
  have hα' : α < ((M - 1 : ℕ) : ℝ) + 1 / 2 := by
    have hM_cast : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := Nat.cast_pred hM
    linarith
  have hw : MemLp (fun t : ℝ ↦ ((t ^ (-α) : ℝ) : ℂ) * H t) 2
      (volume.restrict (Ioo (0 : ℝ) 1)) :=
    memLp_two_rpow_neg_mul_of_eq_pow_mul hg_cont hHg hα'
  refine ⟨hw, ?_⟩
  intro hzero_lp
  have hae_zero :
      (fun t : ℝ ↦ ((t ^ (-α) : ℝ) : ℂ) * H t) =ᵐ[volume.restrict (Ioo (0 : ℝ) 1)] 0 := by
    refine hw.coeFn_toLp.symm.trans ?_
    rw [hzero_lp]
    exact Lp.coeFn_zero ℂ 2 (volume.restrict (Ioo (0 : ℝ) 1))
  have hnhds : {t : ℝ | g t ≠ 0} ∈ 𝓝 (0 : ℝ) :=
    (isOpen_ne.preimage hg_cont).mem_nhds hg0_ne
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  let δ : ℝ := min (r / 2) (1 / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hr_pos) (by norm_num)
  have hδ_lt_one : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hae_δ : (fun t : ℝ ↦ ((t ^ (-α) : ℝ) : ℂ) * H t) =ᵐ[volume.restrict (Ioo (0 : ℝ) δ)] 0 :=
    ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo_right hδ_lt_one.le) hae_zero
  have hfalse_ae : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) δ), False := by
    filter_upwards [hae_δ, self_mem_ae_restrict measurableSet_Ioo] with t ht0 ht
    have ht_pos : 0 < t := ht.1
    have hdist : dist t 0 < r := by
      rw [Real.dist_0_eq_abs, abs_of_pos ht_pos]
      exact lt_of_lt_of_le ht.2 ((min_le_left _ _).trans (half_le_self hr_pos.le))
    have hgt_ne : g t ≠ 0 := hr_sub hdist
    have hrpow_ne : ((t ^ (-α) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos ht_pos (-α)).ne'
    have hpow_ne : (t : ℂ) ^ (M - 1) ≠ 0 :=
      pow_ne_zero (M - 1) (Complex.ofReal_ne_zero.mpr ht_pos.ne')
    have hval_ne : ((t ^ (-α) : ℝ) : ℂ) * H t ≠ 0 := by
      rw [show H t = (t : ℂ) ^ (M - 1) * g t from hHg t]
      exact mul_ne_zero hrpow_ne (mul_ne_zero hpow_ne hgt_ne)
    exact hval_ne ht0
  rw [ae_iff] at hfalse_ae
  simp only [not_false_eq_true, Set.ofPred_true, Measure.restrict_apply_univ, Real.volume_Ioo,
    sub_zero, ENNReal.ofReal_eq_zero] at hfalse_ae
  linarith

end NecessityWitness

/-! ### Adjugate cofactor nonvanishing and asymptotic lower bound -/

section AdjugateAsymptotics

/-- Explicit cofactor formula for the last column of
$\mathrm{adj}((\mathrm{vandermonde}\,\Lambda)^T)$ in terms of the $m \times m$ Vandermonde
determinant on $\Lambda \circ j.\mathrm{succAbove}$. -/
theorem adjugate_transpose_vandermonde_last {m : ℕ} (Λ : Fin (m + 1) → ℝ)
    (j : Fin (m + 1)) :
    Matrix.adjugate (Matrix.vandermonde Λ)ᵀ j (Fin.last m) =
      (-1) ^ (m + (j : ℕ)) * (Matrix.vandermonde (Λ ∘ j.succAbove)).det := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Fin.val_last, Fin.succAbove_last]
  have hsub : ((Matrix.vandermonde Λ)ᵀ).submatrix Fin.castSucc j.succAbove =
      (Matrix.vandermonde (Λ ∘ j.succAbove))ᵀ := by
    ext r s
    rw [Matrix.submatrix_apply, Matrix.transpose_apply, Matrix.transpose_apply,
      Matrix.vandermonde_apply, Matrix.vandermonde_apply, Function.comp_apply, Fin.val_castSucc]
  rw [hsub, Matrix.det_transpose]

/-- Every entry in the last column of $\mathrm{adj}((\mathrm{vandermonde}\,\Lambda)^T)$ is nonzero
whenever $\Lambda : \mathrm{Fin}\,(m + 1) \to \mathbb{R}$ is injective. -/
theorem adjugate_transpose_vandermonde_last_ne_zero {m : ℕ} {Λ : Fin (m + 1) → ℝ}
    (hΛ : Function.Injective Λ) (j : Fin (m + 1)) :
    Matrix.adjugate (Matrix.vandermonde Λ)ᵀ j (Fin.last m) ≠ 0 := by
  rw [adjugate_transpose_vandermonde_last]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) ?_
  exact Matrix.det_vandermonde_ne_zero_iff.mpr (hΛ.comp Fin.succAbove_right_injective)

/-- Uniform asymptotic polynomial lower bound on `Fourier.vandermondeInterpCoeff`: for $M > 0$ and
injective $\Lambda : \mathrm{Fin}\,M \to \mathbb{R}$, there exist $\delta > 0$ and $R > 0$ such that
$\delta |\mu|^{M-1} \le |\mathrm{vandermondeInterpCoeff}\,\Lambda\,\mu\,j|$ for all $|\mu| \ge R$
and all $j \in \mathrm{Fin}\,M$. -/
theorem exists_pos_vandermondeInterpCoeff_lower_bound {M : ℕ} {Λ : Fin M → ℝ}
    (hM : 0 < M) (hΛ : Function.Injective Λ) :
    ∃ δ > 0, ∃ R > 0, ∀ μ : ℝ, R ≤ |μ| → ∀ j : Fin M,
      δ * |μ| ^ (M - 1) ≤ |vandermondeInterpCoeff Λ μ j| := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_one.mpr hM
  simp only [Nat.add_sub_cancel_right]
  let D : ℝ := ((Matrix.vandermonde Λ)ᵀ).det
  have hD_ne : D ≠ 0 := by
    dsimp only [D]
    rw [Matrix.det_transpose]
    exact Matrix.det_vandermonde_ne_zero_iff.mpr hΛ
  let c : Fin (m + 1) → Fin (m + 1) → ℝ :=
    fun j k ↦ -D⁻¹ * Matrix.adjugate (Matrix.vandermonde Λ)ᵀ j k
  have hc_last_pos : ∀ j : Fin (m + 1), 0 < |c j (Fin.last m)| := fun j ↦
    abs_pos.mpr (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hD_ne))
      (adjugate_transpose_vandermonde_last_ne_zero hΛ j))
  let S : Fin (m + 1) → ℝ := fun j ↦ ∑ k ∈ Finset.univ.erase (Fin.last m), |c j k|
  let Rj : Fin (m + 1) → ℝ := fun j ↦ max 1 (2 * S j / |c j (Fin.last m)|)
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty fun j ↦ |c j (Fin.last m)| / 2
  let R : ℝ := Finset.univ.sup' Finset.univ_nonempty Rj
  have hδ_pos : 0 < δ :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ ↦ half_pos (hc_last_pos j)
  have hR_pos : 0 < R :=
    lt_of_lt_of_le zero_lt_one
      ((le_max_left 1 _).trans (Finset.le_sup' Rj (Finset.mem_univ (0 : Fin (m + 1)))))
  refine ⟨δ, hδ_pos, R, hR_pos, fun μ hμ j ↦ ?_⟩
  have hRj_le : Rj j ≤ |μ| := (Finset.le_sup' Rj (Finset.mem_univ j)).trans hμ
  have hμ_ge_one : 1 ≤ |μ| := (le_max_left 1 _).trans hRj_le
  have hμ_pos : 0 < |μ| := lt_of_lt_of_le zero_lt_one hμ_ge_one
  have hμ_ratio : 2 * S j / |c j (Fin.last m)| ≤ |μ| := (le_max_right 1 _).trans hRj_le
  have h2S : 2 * S j ≤ |c j (Fin.last m)| * |μ| := by
    simpa [mul_comm] using (div_le_iff₀ (hc_last_pos j)).mp hμ_ratio
  have hexpand : vandermondeInterpCoeff Λ μ j =
      (∑ k ∈ Finset.univ.erase (Fin.last m), c j k * μ ^ (k : ℕ)) +
        c j (Fin.last m) * μ ^ m := by
    have hadj := congr_fun (vandermondeInterpCoeff_eq_inv_det_smul_adjugate_mulVec hΛ μ) j
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct, Finset.mul_sum] at hadj
    rw [hadj, ← Finset.add_sum_erase _ _ (Finset.mem_univ (Fin.last m)), add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun k _ ↦ ?_
      dsimp only [c, D]
      ring
    · rw [Fin.val_last]
      dsimp only [c, D]
      ring
  let err : ℝ := ∑ k ∈ Finset.univ.erase (Fin.last m), c j k * μ ^ (k : ℕ)
  have herr_mul : |μ| * |err| ≤ S j * |μ| ^ m := by
    calc
      |μ| * |err| ≤ |μ| * ∑ k ∈ Finset.univ.erase (Fin.last m), |c j k * μ ^ (k : ℕ)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hμ_pos.le
      _ = ∑ k ∈ Finset.univ.erase (Fin.last m), |c j k| * (|μ| * |μ| ^ (k : ℕ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [abs_mul, abs_pow]
        ring
      _ ≤ ∑ k ∈ Finset.univ.erase (Fin.last m), |c j k| * |μ| ^ m := by
        refine Finset.sum_le_sum fun k hk ↦ ?_
        have hk_ne : k ≠ Fin.last m := (Finset.mem_erase.mp hk).1
        have hk_lt : (k : ℕ) < m := lt_of_le_of_ne (Nat.lt_succ_iff.mp k.isLt)
          (fun hval ↦ hk_ne (Fin.ext hval))
        have hpow : |μ| * |μ| ^ (k : ℕ) ≤ |μ| ^ m := by
          rw [← pow_succ']
          exact pow_le_pow_right₀ hμ_ge_one (Nat.succ_le_of_lt hk_lt)
        exact mul_le_mul_of_nonneg_left hpow (abs_nonneg _)
      _ = S j * |μ| ^ m := by
        dsimp only [S]
        rw [Finset.sum_mul]
  have herr_bound : |err| ≤ (|c j (Fin.last m)| / 2) * |μ| ^ m := by
    have hpow_nn : 0 ≤ |μ| ^ m := pow_nonneg hμ_pos.le m
    have hmul : |μ| * (2 * |err|) ≤ |μ| * (|c j (Fin.last m)| * |μ| ^ m) := by
      calc
        |μ| * (2 * |err|) = 2 * (|μ| * |err|) := by ring
        _ ≤ 2 * (S j * |μ| ^ m) := by linarith
        _ = (2 * S j) * |μ| ^ m := by ring
        _ ≤ (|c j (Fin.last m)| * |μ|) * |μ| ^ m :=
          mul_le_mul_of_nonneg_right h2S hpow_nn
        _ = |μ| * (|c j (Fin.last m)| * |μ| ^ m) := by ring
    have h2err : 2 * |err| ≤ |c j (Fin.last m)| * |μ| ^ m :=
      le_of_mul_le_mul_left hmul hμ_pos
    linarith
  have htri : |c j (Fin.last m)| * |μ| ^ m ≤ |vandermondeInterpCoeff Λ μ j| + |err| := by
    have heq : c j (Fin.last m) * μ ^ m = vandermondeInterpCoeff Λ μ j - err := by
      rw [hexpand]
      dsimp only [err]
      ring
    calc
      |c j (Fin.last m)| * |μ| ^ m = |c j (Fin.last m) * μ ^ m| := by rw [← abs_pow, ← abs_mul]
      _ = |vandermondeInterpCoeff Λ μ j - err| := by rw [heq]
      _ ≤ |vandermondeInterpCoeff Λ μ j| + |err| := abs_sub _ _
  have hδ_le : δ ≤ |c j (Fin.last m)| / 2 :=
    Finset.inf'_le (fun i ↦ |c i (Fin.last m)| / 2) (Finset.mem_univ j)
  have hδ_pow : δ * |μ| ^ m ≤ (|c j (Fin.last m)| / 2) * |μ| ^ m :=
    mul_le_mul_of_nonneg_right hδ_le (pow_nonneg hμ_pos.le m)
  linarith

end AdjugateAsymptotics

end Fourier

end Papers.arxiv_2406_14260
