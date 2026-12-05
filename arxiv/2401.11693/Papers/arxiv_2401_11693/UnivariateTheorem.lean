module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hannah K. Wayment-Steele, "A translation of
   "On the positive representation of polynomials" by Ernst Meissner", arXiv:2401.11693 (v1),
   https://arxiv.org/abs/2401.11693v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Polynomial.RealNonnegative
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Bounds.Defs
public import Papers.arxiv_2401_11693.Defs
public import Papers.arxiv_2401_11693.HurwitzReduction

import PaperLib.FieldTheory.IsRealClosed.Polynomial
import Mathlib.Algebra.Polynomial.Degree.Domain
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue

/-!
# Univariate Positive Representation Theorem, Minimal Degree, and Support ODE

This module completes the formalization of Section 1 of Ernst Meissner's 1911 paper *Über positive
Darstellungen von Polynomen* (English translation in `arXiv:2401.11693v1`):

1. **Main Univariate Theorem (Section 1 & Section 1.1, eqs. (1)–(3))**:
   * `leadingCoeff_pos_of_forall_nonneg_pos` and `hasPositiveRepresentation_linear_of_pos`:
     positivity of the leading coefficient and negative real roots for polynomials positive on
     `[0, ∞)`.
   * `hasPositiveRepresentation_quadratic_of_angle` and
     `hasPositiveRepresentation_of_isMonicIrreducibleQuadratic`: positive representation of every
     irreducible real quadratic $x^2 - 2 r \cos \phi \, x + r^2$ across the obtuse/right/acute
     regimes $\pi/2 < \phi < \pi$, $\phi = \pi/2$, and $0 < \phi < \pi/2$.
   * `hasPositiveRepresentation_of_monic_forall_nonneg_pos`,
     `hasPositiveRepresentation_of_forall_nonneg_pos`, and
     `hasPositiveRepresentation_iff_forall_nonneg_pos`: complete characterization proving that a
     real polynomial `f : ℝ[X]` admits a positive representation $f(x) = f_2(x) / f_1(x)$ if and
     only if $f(x) > 0$ for all $x \ge 0$.

2. **Minimal Degree Characterization & Weak Hurwitz System (Section 1.2 footnote)**:
   * `exists_hurwitzSystemSolution_iff` and `isLeast_hurwitzSystemSolution_iff`: characterization
     of the minimal multiplier degree $n$ for strict Hurwitz systems via
     $(n + 1)\phi \le \pi < (n + 2)\phi$.
   * `HurwitzWeakSystemSolution`, `exists_hurwitzWeakSystemSolution_iff`, and
     `isLeast_hurwitzWeakSystemSolution_iff`: the weak inequality system ($b_k \ge 0$), realizing
     Hurwitz's degenerate boundary solution $a_k = (a_0 / \sin \phi)\sin((k + 1)\phi)$ and the
     minimal-degree condition $(n + 1)\phi < \pi \le (n + 2)\phi$.

3. **Support-Function ODE Existence (Section 1.2, eq. (6), Fig. 6)**:
   * `exists_support_ode_solution`: global variation-of-parameters construction of a $C^2$ support
     function $p$ with $p(0) = p(u_1) = 0$, $u_1 > \pi$, $p > 0$ on $(0, u_1)$, and
     $p(u) + p''(u) = \rho(u)$ for any continuous positive radius of curvature $\rho : ℝ → ℝ$.
   * `hurwitzDegenerateSeq_support_ode_zero`: verification that $p(u) = (a_0 / \sin \phi)\sin u$
     solves the homogeneous equation $p + p'' = 0$ and samples to `hurwitzDegenerateSeq a₀ φ`.

## Main declarations

* `Papers.arxiv_2401_11693.leadingCoeff_pos_of_forall_nonneg_pos`
* `Papers.arxiv_2401_11693.hasPositiveRepresentation_linear_of_pos`
* `Papers.arxiv_2401_11693.hasPositiveRepresentation_quadratic_of_angle`
* `Papers.arxiv_2401_11693.hasPositiveRepresentation_of_isMonicIrreducibleQuadratic`
* `Papers.arxiv_2401_11693.hasPositiveRepresentation_of_monic_forall_nonneg_pos`
* `Papers.arxiv_2401_11693.hasPositiveRepresentation_of_forall_nonneg_pos`
* `Papers.arxiv_2401_11693.hasPositiveRepresentation_iff_forall_nonneg_pos`
* `Papers.arxiv_2401_11693.exists_hurwitzSystemSolution_iff`
* `Papers.arxiv_2401_11693.isLeast_hurwitzSystemSolution_iff`
* `Papers.arxiv_2401_11693.HurwitzWeakSystemSolution`
* `Papers.arxiv_2401_11693.exists_hurwitzWeakSystemSolution_iff`
* `Papers.arxiv_2401_11693.isLeast_hurwitzWeakSystemSolution_iff`
* `Papers.arxiv_2401_11693.exists_support_ode_solution`
* `Papers.arxiv_2401_11693.pi_le_of_support_ode_nonneg`
* `Papers.arxiv_2401_11693.hurwitzWeakSystemSolution_of_support_ode_nonneg`
* `Papers.arxiv_2401_11693.hurwitzDegenerateSeq_support_ode_zero`

## Source correspondence

In `Positive_Rational_Polynomials.tex`:

* Section 1 (`eqs. (1)–(3)`, lines 43–62) and Section 1.1 (lines 69–108):
  `leadingCoeff_pos_of_forall_nonneg_pos`, `hasPositiveRepresentation_linear_of_pos`,
  `hasPositiveRepresentation_quadratic_of_angle`,
  `hasPositiveRepresentation_of_isMonicIrreducibleQuadratic`,
  `hasPositiveRepresentation_of_monic_forall_nonneg_pos`,
  `hasPositiveRepresentation_of_forall_nonneg_pos`,
  `hasPositiveRepresentation_iff_forall_nonneg_pos`.
* Section 1.2 footnote (`Figs. 3–4`, lines 168–191 & 230–237):
  `exists_hurwitzSystemSolution_iff`, `isLeast_hurwitzSystemSolution_iff`,
  `HurwitzWeakSystemSolution`, `exists_hurwitzWeakSystemSolution_iff`,
  `isLeast_hurwitzWeakSystemSolution_iff`.
* Section 1.2 (`eq. (6)`, `Fig. 6`, lines 214–240):
  `exists_support_ode_solution`, `pi_le_of_support_ode_nonneg`,
  `hurwitzWeakSystemSolution_of_support_ode_nonneg`, `hurwitzDegenerateSeq_support_ode_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_11693

open Polynomial

section UnivariateMainTheorem

/-- Any real polynomial `f : ℝ[X]` strictly positive on `[0, ∞)` is nonzero and has strictly
positive leading coefficient. -/
theorem leadingCoeff_pos_of_forall_nonneg_pos {f : ℝ[X]}
    (hf : ∀ x : ℝ, 0 ≤ x → 0 < f.eval x) :
    f ≠ 0 ∧ 0 < f.leadingCoeff := by
  have hf0 : f ≠ 0 := by
    rintro rfl
    simpa using hf 0 le_rfl
  refine ⟨hf0, ?_⟩
  by_cases hdeg : f.degree ≤ 0
  · have hfeq := eq_C_of_degree_le_zero hdeg
    have h0 := hf 0 le_rfl
    rw [hfeq, eval_C] at h0
    rwa [hfeq, leadingCoeff_C]
  · replace hdeg : 0 < f.degree := not_le.mp hdeg
    by_contra hle
    have hlc : f.leadingCoeff ≤ 0 := not_lt.mp hle
    have htend := f.tendsto_atBot_of_leadingCoeff_nonpos hdeg hlc
    obtain ⟨x, hxbot, hxnonneg⟩ :=
      ((htend.eventually_lt_atBot 0).and (Filter.eventually_ge_atTop (0 : ℝ))).exists
    exact (hf x hxnonneg).not_gt hxbot

/-- A monic linear polynomial `X - C r` strictly positive on `[0, ∞)` has `r < 0` and admits a
positive representation (Section 1.1). -/
theorem hasPositiveRepresentation_linear_of_pos {r : ℝ}
    (hr : ∀ x : ℝ, 0 ≤ x → 0 < (X - C r : ℝ[X]).eval x) :
    r < 0 ∧ HasPositiveRepresentation (X - C r) := by
  have h0 := hr 0 le_rfl
  simp only [eval_sub, eval_X, eval_C, zero_sub, neg_pos] at h0
  have heq : (X - C r : ℝ[X]) = X + C (-r) := by simp [sub_eq_add_neg]
  refine ⟨h0, ?_⟩
  rw [heq]
  exact (hasPositiveCoeffs_X_add_C (neg_pos.mpr h0)).hasPositiveRepresentation

/-- Every real quadratic $x^2 - 2 r \cos \phi \, x + r^2$ with `0 < r` and `0 < φ < π` admits a
positive representation (Section 1.1 & Section 1.2). -/
theorem hasPositiveRepresentation_quadratic_of_angle {r φ : ℝ} (hr : 0 < r) (hφ0 : 0 < φ)
    (hφπ : φ < Real.pi) :
    HasPositiveRepresentation (X ^ 2 - C (2 * r * Real.cos φ) * X + C (r ^ 2)) := by
  rcases lt_trichotomy φ (Real.pi / 2) with hlt | rfl | hgt
  · obtain ⟨n, hn⟩ := exists_nat_gt (Real.pi / φ)
    have hn_mul : Real.pi < (n : ℝ) * φ := (div_lt_iff₀ hφ0).mp hn
    have hn2 : Real.pi < (n + 2 : ℝ) * φ := by nlinarith
    obtain ⟨a, hsol⟩ := exists_hurwitzSystemSolution_of_pi_lt hφ0 hlt n hn2
    exact hasPositiveRepresentation_quadratic_of_hurwitzSystem hr hsol
  · have hsol : HurwitzSystemSolution (Real.pi / 2) (fun _ ↦ 1) 1 := by
      refine ⟨fun k _ ↦ zero_lt_one, fun k hk ↦ ?_⟩
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk with rfl | rfl
      · rw [hurwitzDiffSeq_zero_of_pos (Real.pi / 2) _ (le_refl 1), Real.cos_pi_div_two]
        norm_num
      · rw [hurwitzDiffSeq_last_of_pos (Real.pi / 2) _ (le_refl 1), Real.cos_pi_div_two]
        norm_num
    exact hasPositiveRepresentation_quadratic_of_hurwitzSystem hr hsol
  · have hcos_neg : Real.cos φ < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt hgt (by linarith [Real.pi_pos])
    have hb_pos : 0 < -(2 * r * Real.cos φ) := by nlinarith
    have heq :
        (X ^ 2 - C (2 * r * Real.cos φ) * X + C (r ^ 2) : ℝ[X]) =
          X ^ 2 + C (-(2 * r * Real.cos φ)) * X + C (r ^ 2) := by
      simp only [sub_eq_add_neg, C_neg, neg_mul]
    rw [heq]
    exact (hasPositiveCoeffs_quadratic hb_pos (sq_pos_of_pos hr)).hasPositiveRepresentation

/-- Every monic irreducible real quadratic polynomial admits a positive representation
(Section 1.1). -/
theorem hasPositiveRepresentation_of_isMonicIrreducibleQuadratic {q : ℝ[X]}
    (hq : q.IsMonicIrreducibleQuadratic) :
    HasPositiveRepresentation q := by
  obtain ⟨b, c, hc, rfl⟩ :=
    Polynomial.isMonicIrreducibleQuadratic_iff_exists_sq_add_C_pos.mp hq
  set s := Real.sqrt c
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hc
  have hs_sq : s ^ 2 = c := Real.sq_sqrt hc.le
  set z : ℂ := Complex.ofReal b + Complex.I * Complex.ofReal s
  have hz_re : z.re = b := by simp [z]
  have hz_im : z.im = s := by simp [z]
  have hz_ne : z ≠ 0 := by
    intro h0
    have him := congrArg Complex.im h0
    simp only [Complex.zero_im, hz_im] at him
    exact hs_pos.ne' him
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz_ne
  have harg_nonneg : 0 ≤ Complex.arg z := Complex.arg_nonneg_iff.mpr (hz_im ▸ hs_pos.le)
  have harg_ne_zero : Complex.arg z ≠ 0 := by
    intro h0
    have him := (Complex.arg_eq_zero_iff.mp h0).2
    linarith [hz_im, hs_pos]
  have harg_pos : 0 < Complex.arg z := lt_of_le_of_ne harg_nonneg harg_ne_zero.symm
  have harg_lt_pi : Complex.arg z < Real.pi := by
    refine lt_of_le_of_ne (Complex.arg_le_pi z) fun heq ↦ ?_
    have him := (Complex.arg_eq_pi_iff.mp heq).2
    linarith [hz_im, hs_pos]
  have hcos : ‖z‖ * Real.cos (Complex.arg z) = b := by
    rw [Complex.norm_mul_cos_arg z, hz_re]
  have hnorm_sq : ‖z‖ ^ 2 = b ^ 2 + c := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz_re, hz_im]
    linarith [show s * s = s ^ 2 by ring]
  have hquad_eq :
      ((X - C b) ^ 2 + C c : ℝ[X]) =
        X ^ 2 - C (2 * ‖z‖ * Real.cos (Complex.arg z)) * X + C (‖z‖ ^ 2) := by
    rw [show 2 * ‖z‖ * Real.cos (Complex.arg z) = 2 * (‖z‖ * Real.cos (Complex.arg z)) by ring,
      hcos, hnorm_sq, sub_sq]
    simp only [map_mul, map_ofNat, map_pow, map_add]
    ring
  rw [hquad_eq]
  exact hasPositiveRepresentation_quadratic_of_angle hnorm_pos harg_pos harg_lt_pi

/-- Every monic real polynomial strictly positive on `[0, ∞)` admits a positive representation
(Section 1 & Section 1.1). -/
theorem hasPositiveRepresentation_of_monic_forall_nonneg_pos {f : ℝ[X]} (hf_mon : f.Monic)
    (hf_pos : ∀ x : ℝ, 0 ≤ x → 0 < f.eval x) :
    HasPositiveRepresentation f := by
  obtain ⟨Q, hQ, hf_eq⟩ :=
    Polynomial.exists_prod_linear_mul_quadratics_of_isRealClosed hf_mon.ne_zero
  rw [hf_mon.leadingCoeff, C_1, one_mul] at hf_eq
  have hlin : HasPositiveRepresentation (f.roots.map fun r ↦ X - C r).prod := by
    refine hasPositiveRepresentation_multisetProd fun p hp ↦ ?_
    obtain ⟨r, hr_mem, rfl⟩ := Multiset.mem_map.mp hp
    have hroot : f.IsRoot r := (mem_roots hf_mon.ne_zero).mp hr_mem
    refine (hasPositiveRepresentation_linear_of_pos fun x hx ↦ ?_).2
    by_contra hle
    simp only [eval_sub, eval_X, eval_C, not_lt, sub_nonpos] at hle
    have hr_nonneg : 0 ≤ r := le_trans hx hle
    exact (hf_pos r hr_nonneg).ne' hroot.eq_zero
  have hquad : HasPositiveRepresentation Q.prod :=
    hasPositiveRepresentation_multisetProd fun q hq ↦
      hasPositiveRepresentation_of_isMonicIrreducibleQuadratic
        (Polynomial.isMonicIrreducibleQuadratic_iff.mpr
          ⟨(hQ q hq).1, (hQ q hq).2.2, (hQ q hq).2.1⟩)
  rw [hf_eq]
  exact hlin.mul hquad

/-- Every real polynomial strictly positive on `[0, ∞)` admits a positive representation
(Meissner–Laguerre univariate theorem, eqs. (1)–(3)). -/
theorem hasPositiveRepresentation_of_forall_nonneg_pos {f : ℝ[X]}
    (hf_pos : ∀ x : ℝ, 0 ≤ x → 0 < f.eval x) :
    HasPositiveRepresentation f := by
  obtain ⟨hf0, hlc⟩ := leadingCoeff_pos_of_forall_nonneg_pos hf_pos
  let g : ℝ[X] := C f.leadingCoeff⁻¹ * f
  have hg_mon : g.Monic := by
    dsimp only [g]
    rw [mul_comm]
    exact monic_mul_leadingCoeff_inv hf0
  have hg_pos : ∀ x : ℝ, 0 ≤ x → 0 < g.eval x := fun x hx ↦ by
    simp only [g, eval_mul, eval_C]
    exact mul_pos (inv_pos.mpr hlc) (hf_pos x hx)
  obtain ⟨f₁, f₂, hf₁, hf₂, hmul⟩ :=
    hasPositiveRepresentation_of_monic_forall_nonneg_pos hg_mon hg_pos
  refine ⟨f₁, C f.leadingCoeff * f₂, hf₁, hf₂.smul hlc, ?_⟩
  have hfg : C f.leadingCoeff * g = f := by
    dsimp only [g]
    rw [← mul_assoc, ← C_mul, mul_inv_cancel₀ hlc.ne', C_1, one_mul]
  calc
    f * f₁ = (C f.leadingCoeff * g) * f₁ := by rw [hfg]
    _ = C f.leadingCoeff * (g * f₁) := by ring
    _ = C f.leadingCoeff * f₂ := by rw [hmul]

/-- Characterization of univariate positive representations (eqs. (2)–(3)): a real polynomial
`f : ℝ[X]` admits a positive representation if and only if `0 < f.eval x` for all `0 ≤ x`. -/
theorem hasPositiveRepresentation_iff_forall_nonneg_pos {f : ℝ[X]} :
    HasPositiveRepresentation f ↔ ∀ x : ℝ, 0 ≤ x → 0 < f.eval x := by
  refine ⟨?_, hasPositiveRepresentation_of_forall_nonneg_pos⟩
  rintro ⟨f₁, f₂, hf₁, hf₂, hmul⟩ x hx
  have h1 := hf₁.eval_pos hx
  have h2 := hf₂.eval_pos hx
  have hev : f.eval x * f₁.eval x = f₂.eval x := by
    simpa [eval_mul] using congrArg (eval x) hmul
  rw [← hev] at h2
  exact pos_of_mul_pos_left h2 h1.le

end UnivariateMainTheorem

section MinimalDegreeAndWeakSystem

/-- Existence of a strict Hurwitz system solution of degree `n` for `0 < φ < π / 2` is equivalent
to `Real.pi < (n + 2 : ℝ) * φ` (Section 1.2 footnote). -/
theorem exists_hurwitzSystemSolution_iff {φ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < Real.pi / 2) (n : ℕ) :
    (∃ a : ℕ → ℝ, HurwitzSystemSolution φ a n) ↔ Real.pi < (n + 2 : ℝ) * φ :=
  ⟨fun hex ↦ by
    by_contra hle
    exact not_hurwitzSystemSolution_of_le_pi hφ0 (not_lt.mp hle) hex,
    exists_hurwitzSystemSolution_of_pi_lt hφ0 hφ2 n⟩

/-- Minimal-degree characterization for strict Hurwitz systems (Section 1.2 footnote, line 190):
`n` is the least degree admitting a strict solution iff `(n + 1) * φ ≤ π < (n + 2) * φ`. -/
theorem isLeast_hurwitzSystemSolution_iff {φ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < Real.pi / 2) (n : ℕ) :
    IsLeast {m : ℕ | ∃ a : ℕ → ℝ, HurwitzSystemSolution φ a m} n ↔
      (n + 1 : ℝ) * φ ≤ Real.pi ∧ Real.pi < (n + 2 : ℝ) * φ := by
  simp only [IsLeast, Set.mem_ofPred_eq, lowerBounds, exists_hurwitzSystemSolution_iff hφ0 hφ2]
  constructor
  · rintro ⟨hgt, hmin⟩
    refine ⟨?_, hgt⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Nat.cast_zero, zero_add, one_mul]
      linarith [Real.pi_pos]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      by_contra hlt
      have hk_gt : Real.pi < (k + 2 : ℝ) * φ := by
        have hcast : ((k + 1 : ℕ) + 1 : ℝ) = (k + 2 : ℝ) := by push_cast; ring
        rw [hcast] at hlt
        exact not_le.mp hlt
      have hk_le := hmin hk_gt
      omega
  · rintro ⟨hle, hgt⟩
    refine ⟨hgt, fun m hm ↦ ?_⟩
    have hlt_mul : (n + 1 : ℝ) * φ < (m + 2 : ℝ) * φ := lt_of_le_of_lt hle hm
    have hlt_cast : (n + 1 : ℝ) < (m + 2 : ℝ) := (mul_lt_mul_iff_left₀ hφ0).mp hlt_mul
    have hlt_nat : n + 1 < m + 2 := by exact_mod_cast hlt_cast
    omega

/-- Weak Hurwitz inequality system (Section 1.2 footnote, lines 168 & 230): `a k > 0` and
`b k = a_{k-1} + a_{k+1} - 2 a_k cos φ ≥ 0` for all `0 ≤ k ≤ n`. -/
@[expose] def HurwitzWeakSystemSolution (φ : ℝ) (a : ℕ → ℝ) (n : ℕ) : Prop :=
  (∀ k ≤ n, 0 < a k) ∧ (∀ k ≤ n, 0 ≤ hurwitzDiffSeq φ a n k)

/-- Unapplied unfolding equation for `HurwitzWeakSystemSolution`. -/
theorem hurwitzWeakSystemSolution_def :
    HurwitzWeakSystemSolution =
      fun (φ : ℝ) (a : ℕ → ℝ) (n : ℕ) ↦
        (∀ k ≤ n, 0 < a k) ∧ (∀ k ≤ n, 0 ≤ hurwitzDiffSeq φ a n k) :=
  rfl

/-- Characterization of `HurwitzWeakSystemSolution`. -/
@[simp, grind =]
theorem hurwitzWeakSystemSolution_iff {φ : ℝ} {a : ℕ → ℝ} {n : ℕ} :
    HurwitzWeakSystemSolution φ a n ↔
      (∀ k ≤ n, 0 < a k) ∧ (∀ k ≤ n, 0 ≤ hurwitzDiffSeq φ a n k) :=
  Iff.rfl

/-- Every strict Hurwitz system solution is also a weak Hurwitz system solution. -/
theorem HurwitzSystemSolution.toWeak {φ : ℝ} {a : ℕ → ℝ} {n : ℕ}
    (hsol : HurwitzSystemSolution φ a n) :
    HurwitzWeakSystemSolution φ a n :=
  ⟨hsol.1, fun k hk ↦ (hsol.2 k hk).le⟩

/-- Trigonometric identity `sin (m * φ) + sin ((m + 2) * φ) = 2 * sin ((m + 1) * φ) * cos φ`. -/
private lemma sin_add_sin_two_step (m : ℕ) (φ : ℝ) :
    Real.sin ((m : ℝ) * φ) + Real.sin ((m + 2 : ℝ) * φ) =
      2 * Real.sin ((m + 1 : ℝ) * φ) * Real.cos φ := by
  have hsub : Real.sin ((m : ℝ) * φ) =
      Real.sin ((m + 1 : ℝ) * φ) * Real.cos φ - Real.cos ((m + 1 : ℝ) * φ) * Real.sin φ := by
    have heq : (m : ℝ) * φ = (m + 1 : ℝ) * φ - φ := by ring
    rw [heq, Real.sin_sub]
  have hadd : Real.sin ((m + 2 : ℝ) * φ) =
      Real.sin ((m + 1 : ℝ) * φ) * Real.cos φ + Real.cos ((m + 1 : ℝ) * φ) * Real.sin φ := by
    have heq : (m + 2 : ℝ) * φ = (m + 1 : ℝ) * φ + φ := by ring
    rw [heq, Real.sin_add]
  linarith

/-- Telescoping identity for `hurwitzDiffSeq φ a n k * Real.sin ((k + 1) * φ)`. -/
private lemma hurwitzDiffSeq_mul_sin_telescoping (φ : ℝ) (a : ℕ → ℝ) (n k : ℕ) :
    hurwitzDiffSeq φ a n k * Real.sin ((k + 1 : ℝ) * φ) =
      ((if 0 < k ∧ k ≤ n + 1 then a (k - 1) else 0) * Real.sin ((k + 1 : ℝ) * φ) -
        (if k ≤ n then a k else 0) * Real.sin ((k : ℝ) * φ)) -
      ((if k + 1 ≤ n + 1 then a k else 0) * Real.sin (((k + 1 : ℕ) + 1 : ℝ) * φ) -
        (if k < n then a (k + 1) else 0) * Real.sin ((k + 1 : ℝ) * φ)) := by
  rw [hurwitzDiffSeq_def]
  have htri := sin_add_sin_two_step k φ
  have hk_iff : k + 1 ≤ n + 1 ↔ k ≤ n := Nat.succ_le_succ_iff
  have hk2 : (((k + 1 : ℕ) + 1 : ℝ)) = (k + 2 : ℝ) := by push_cast; ring
  simp only [hk_iff, hk2]
  calc
    ((if 0 < k ∧ k ≤ n + 1 then a (k - 1) else 0) +
          (if k < n then a (k + 1) else 0) -
          2 * (if k ≤ n then a k else 0) * Real.cos φ) * Real.sin ((k + 1 : ℝ) * φ)
      = (if 0 < k ∧ k ≤ n + 1 then a (k - 1) else 0) * Real.sin ((k + 1 : ℝ) * φ) +
          (if k < n then a (k + 1) else 0) * Real.sin ((k + 1 : ℝ) * φ) -
          (if k ≤ n then a k else 0) * (2 * Real.sin ((k + 1 : ℝ) * φ) * Real.cos φ) := by ring
    _ = ((if 0 < k ∧ k ≤ n + 1 then a (k - 1) else 0) * Real.sin ((k + 1 : ℝ) * φ) -
          (if k ≤ n then a k else 0) * Real.sin ((k : ℝ) * φ)) -
        ((if k ≤ n then a k else 0) * Real.sin ((k + 2 : ℝ) * φ) -
          (if k < n then a (k + 1) else 0) * Real.sin ((k + 1 : ℝ) * φ)) := by
        rw [← htri]; ring

/-- Existence of a weak Hurwitz system solution of degree `n` for `0 < φ < π / 2` is equivalent
to `Real.pi ≤ (n + 2 : ℝ) * φ` (Section 1.2 footnote). -/
theorem exists_hurwitzWeakSystemSolution_iff {φ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < Real.pi / 2)
    (n : ℕ) :
    (∃ a : ℕ → ℝ, HurwitzWeakSystemSolution φ a n) ↔ Real.pi ≤ (n + 2 : ℝ) * φ := by
  constructor
  · rintro ⟨a, hweak⟩
    by_contra hlt
    replace hlt : (n + 2 : ℝ) * φ < Real.pi := not_le.mp hlt
    let f : ℕ → ℝ := fun k ↦
      (if 0 < k ∧ k ≤ n + 1 then a (k - 1) else 0) * Real.sin ((k + 1 : ℝ) * φ) -
        (if k ≤ n then a k else 0) * Real.sin ((k : ℝ) * φ)
    have hsum_nonneg :
        0 ≤ ∑ k ∈ Finset.range (n + 1), hurwitzDiffSeq φ a n k * Real.sin ((k + 1 : ℝ) * φ) := by
      refine Finset.sum_nonneg fun k hk ↦ ?_
      rw [Finset.mem_range, Nat.lt_succ_iff] at hk
      have hb : 0 ≤ hurwitzDiffSeq φ a n k := hweak.2 k hk
      have hpos1 : 0 < (k + 1 : ℝ) * φ := mul_pos (by positivity) hφ0
      have hlt1 : (k + 1 : ℝ) * φ < Real.pi := by
        have hle' : (k + 1 : ℝ) < (n + 2 : ℝ) := by exact_mod_cast (show k + 1 < n + 2 by omega)
        nlinarith
      exact mul_nonneg hb (Real.sin_pos_of_pos_of_lt_pi hpos1 hlt1).le
    have hsum_eq :
        (∑ k ∈ Finset.range (n + 1), hurwitzDiffSeq φ a n k * Real.sin ((k + 1 : ℝ) * φ)) =
          f 0 - f (n + 1) := by
      have hterm : ∀ k ∈ Finset.range (n + 1),
          hurwitzDiffSeq φ a n k * Real.sin ((k + 1 : ℝ) * φ) = f k - f (k + 1) := by
        intro k _
        have h := hurwitzDiffSeq_mul_sin_telescoping φ a n k
        dsimp only [f]
        rw [h]
        have h1 : 0 < k + 1 := Nat.succ_pos k
        have h2 : k + 1 ≤ n + 1 ↔ k ≤ n := Nat.succ_le_succ_iff
        have h3 : k + 1 - 1 = k := Nat.succ_sub_one k
        have h4 : k + 1 ≤ n ↔ k < n := Nat.succ_le_iff
        have h5 : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; rfl
        simp only [h1, true_and, h2, h3, h4, h5]
      rw [Finset.sum_congr rfl hterm, Finset.sum_range_sub']
    have hf0 : f 0 = 0 := by simp [f]
    have hfn1 : f (n + 1) = a n * Real.sin ((n + 2 : ℝ) * φ) := by
      dsimp only [f]
      have h1 : 0 < n + 1 ∧ n + 1 ≤ n + 1 := ⟨Nat.succ_pos n, le_refl _⟩
      have h2 : ¬ n + 1 ≤ n := Nat.not_succ_le_self n
      have h3 : ((n + 1 : ℕ) + 1 : ℝ) * φ = (n + 2 : ℝ) * φ := by push_cast; ring
      simp only [h1, and_self, ↓reduceIte, Nat.add_sub_cancel, h2, zero_mul, sub_zero]
      rw [h3]
    rw [hsum_eq, hf0, hfn1, zero_sub] at hsum_nonneg
    have hsin_pos : 0 < Real.sin ((n + 2 : ℝ) * φ) :=
      Real.sin_pos_of_pos_of_lt_pi (mul_pos (by positivity) hφ0) hlt
    have han_pos : 0 < a n := hweak.1 n (le_refl n)
    linarith [mul_pos han_pos hsin_pos]
  · intro hle
    rcases eq_or_lt_of_le hle with heq | hgt
    · have h1 : (n + 1 : ℝ) * φ < Real.pi := by linarith
      obtain ⟨ha, hb_zero, -⟩ :=
        hurwitzDegenerateSeq_properties zero_lt_one hφ0 hφ2 h1 hle
      refine ⟨hurwitzDegenerateSeq 1 φ, ha, fun k hk ↦ ?_⟩
      rcases lt_or_eq_of_le hk with hlt | rfl
      · exact (hb_zero k hlt).ge
      · have hk1 : 1 ≤ k := by
          by_contra hnot
          have hk0 : k = 0 := by omega
          rcases hk0 with rfl
          simp only [Nat.cast_zero, zero_add] at heq
          linarith
        rw [hurwitzDiffSeq_last_of_pos φ _ hk1]
        change 0 ≤
          1 / Real.sin φ * Real.sin (((k - 1 : ℕ) + 1 : ℝ) * φ) -
            2 * (1 / Real.sin φ * Real.sin ((k + 1 : ℝ) * φ)) * Real.cos φ
        have hsub1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub hk1, Nat.cast_one]
        have ha1 : (((k - 1 : ℕ) + 1 : ℝ) * φ) = (k : ℝ) * φ := by rw [hsub1]; ring
        have hsin_add := sin_add_sin_two_step k φ
        rw [← heq, Real.sin_pi, add_zero] at hsin_add
        rw [ha1]
        have hval :
            1 / Real.sin φ * Real.sin ((k : ℝ) * φ) -
              2 * (1 / Real.sin φ * Real.sin ((k + 1 : ℝ) * φ)) * Real.cos φ = 0 := by
          calc
            1 / Real.sin φ * Real.sin ((k : ℝ) * φ) -
                2 * (1 / Real.sin φ * Real.sin ((k + 1 : ℝ) * φ)) * Real.cos φ
              = (1 / Real.sin φ) *
                  (Real.sin ((k : ℝ) * φ) - 2 * Real.sin ((k + 1 : ℝ) * φ) * Real.cos φ) := by ring
            _ = 0 := by rw [hsin_add, sub_self, mul_zero]
        exact hval.ge
    · obtain ⟨a, hsol⟩ := exists_hurwitzSystemSolution_of_pi_lt hφ0 hφ2 n hgt
      exact ⟨a, hsol.toWeak⟩

/-- Minimal-degree characterization for weak Hurwitz systems (Section 1.2 footnote, line 170):
`n` is the least degree admitting a weak solution iff `(n + 1) * φ < π ≤ (n + 2) * φ`. -/
theorem isLeast_hurwitzWeakSystemSolution_iff {φ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < Real.pi / 2)
    (n : ℕ) :
    IsLeast {m : ℕ | ∃ a : ℕ → ℝ, HurwitzWeakSystemSolution φ a m} n ↔
      (n + 1 : ℝ) * φ < Real.pi ∧ Real.pi ≤ (n + 2 : ℝ) * φ := by
  simp only [IsLeast, Set.mem_ofPred_eq, lowerBounds,
    exists_hurwitzWeakSystemSolution_iff hφ0 hφ2]
  constructor
  · rintro ⟨hle, hmin⟩
    refine ⟨?_, hle⟩
    rcases eq_or_ne n 0 with rfl | hn0
    · simp only [Nat.cast_zero, zero_add, one_mul]
      linarith [Real.pi_pos]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
      by_contra hge
      have hk_ge : Real.pi ≤ (k + 2 : ℝ) * φ := by
        have hcast : ((k + 1 : ℕ) + 1 : ℝ) = (k + 2 : ℝ) := by push_cast; ring
        rw [hcast] at hge
        exact not_lt.mp hge
      have hk_le := hmin hk_ge
      omega
  · rintro ⟨hlt, hle⟩
    refine ⟨hle, fun m hm ↦ ?_⟩
    have hlt_mul : (n + 1 : ℝ) * φ < (m + 2 : ℝ) * φ := lt_of_lt_of_le hlt hm
    have hlt_cast : (n + 1 : ℝ) < (m + 2 : ℝ) := (mul_lt_mul_iff_left₀ hφ0).mp hlt_mul
    have hlt_nat : n + 1 < m + 2 := by exact_mod_cast hlt_cast
    omega

end MinimalDegreeAndWeakSystem

section SupportODEExistence

/-- Derivative of `u ↦ ∫ t in (0 : ℝ)..u, ρ t * Real.cos t` for continuous `ρ`. -/
private lemma hasDerivAt_integral_mul_cos {ρ : ℝ → ℝ} (hcont : Continuous ρ) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, ρ t * Real.cos t) (ρ u * Real.cos u) u := by
  have hc : Continuous fun t : ℝ ↦ ρ t * Real.cos t := hcont.mul Real.continuous_cos
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable 0 u)
    (hc.stronglyMeasurableAtFilter _ _) hc.continuousAt

/-- Derivative of `u ↦ ∫ t in (0 : ℝ)..u, ρ t * Real.sin t` for continuous `ρ`. -/
private lemma hasDerivAt_integral_mul_sin {ρ : ℝ → ℝ} (hcont : Continuous ρ) (u : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∫ t in (0 : ℝ)..x, ρ t * Real.sin t) (ρ u * Real.sin u) u := by
  have hs : Continuous fun t : ℝ ↦ ρ t * Real.sin t := hcont.mul Real.continuous_sin
  exact intervalIntegral.integral_hasDerivAt_right (hs.intervalIntegrable 0 u)
    (hs.stronglyMeasurableAtFilter _ _) hs.continuousAt

/-- Particular variation-of-parameters integral
$p_0(u) = \sin u \int_0^u \rho(t) \cos t \, dt - \cos u \int_0^u \rho(t) \sin t \, dt$
solving $p_0 + p_0'' = \rho$ with $p_0(0) = p_0'(0) = 0$. -/
private noncomputable def supportParticular (ρ : ℝ → ℝ) (u : ℝ) : ℝ :=
  Real.sin u * (∫ t in (0 : ℝ)..u, ρ t * Real.cos t) -
    Real.cos u * (∫ t in (0 : ℝ)..u, ρ t * Real.sin t)

/-- First derivative formula for `supportParticular ρ`. -/
private lemma hasDerivAt_supportParticular {ρ : ℝ → ℝ} (hcont : Continuous ρ) (u : ℝ) :
    HasDerivAt (supportParticular ρ)
      (Real.cos u * (∫ t in (0 : ℝ)..u, ρ t * Real.cos t) +
        Real.sin u * (∫ t in (0 : ℝ)..u, ρ t * Real.sin t)) u := by
  have hd1 := (Real.hasDerivAt_sin u).fun_mul (hasDerivAt_integral_mul_cos hcont u)
  have hd2 := (Real.hasDerivAt_cos u).fun_mul (hasDerivAt_integral_mul_sin hcont u)
  unfold supportParticular
  convert hd1.fun_sub hd2 using 1
  ring

/-- Convolution representation $p_0(u) = \int_0^u \rho(t) \sin(u - t) \, dt$ of
`supportParticular ρ`. -/
private lemma supportParticular_eq_integral {ρ : ℝ → ℝ} (hcont : Continuous ρ) (u : ℝ) :
    supportParticular ρ u = ∫ t in (0 : ℝ)..u, ρ t * Real.sin (u - t) := by
  have hint_cont : Continuous fun t : ℝ ↦ ρ t * Real.sin (u - t) :=
    hcont.mul (Real.continuous_sin.comp (continuous_const.sub continuous_id))
  have hderiv : ∀ t : ℝ,
      HasDerivAt
        (fun x : ℝ ↦
          Real.sin u * (∫ s in (0 : ℝ)..x, ρ s * Real.cos s) -
            Real.cos u * (∫ s in (0 : ℝ)..x, ρ s * Real.sin s))
        (ρ t * Real.sin (u - t)) t := by
    intro t
    convert (((hasDerivAt_integral_mul_cos hcont t).const_mul (Real.sin u)).sub
      ((hasDerivAt_integral_mul_sin hcont t).const_mul (Real.cos u))) using 1
    rw [Real.sin_sub]
    ring
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t)
    (hint_cont.intervalIntegrable 0 u)
  simp only [intervalIntegral.integral_same, mul_zero, sub_zero] at hftc
  exact hftc.symm

/-- Existence of a support-function solution to eq. (6) (Section 1.2, lines 214–221, Fig. 6):
for any continuous strictly positive curvature radius `ρ : ℝ → ℝ`, there exist `p : ℝ → ℝ` and
`u₁ > π` with `ContDiff ℝ 2 p`, `p 0 = 0`, `p u₁ = 0`, `p u > 0` on `(0, u₁)`, and
`p u + p'' u = ρ u` everywhere. -/
theorem exists_support_ode_solution {ρ : ℝ → ℝ} (hcont : Continuous ρ)
    (hpos : ∀ u : ℝ, 0 < ρ u) :
    ∃ (p : ℝ → ℝ) (u₁ : ℝ), Real.pi < u₁ ∧ ContDiff ℝ 2 p ∧ p 0 = 0 ∧ p u₁ = 0 ∧
      (∀ u ∈ Set.Ioo 0 u₁, 0 < p u) ∧ (∀ u : ℝ, p u + deriv (deriv p) u = ρ u) := by
  let p₀ : ℝ → ℝ := supportParticular ρ
  let A : ℝ := max 0 (p₀ (3 * Real.pi / 2)) + 1
  let p : ℝ → ℝ := fun u ↦ A * Real.sin u + p₀ u
  have hA_pos : 0 < A := by
    dsimp only [A]
    linarith [le_max_left (0 : ℝ) (p₀ (3 * Real.pi / 2))]
  have hp_deriv1 : ∀ u : ℝ,
      HasDerivAt p
        (A * Real.cos u + Real.cos u * (∫ t in (0 : ℝ)..u, ρ t * Real.cos t) +
          Real.sin u * (∫ t in (0 : ℝ)..u, ρ t * Real.sin t)) u := by
    intro u
    convert (((Real.hasDerivAt_sin u).const_mul A).fun_add (hasDerivAt_supportParticular hcont u))
      using 1
    ring
  have hp_diff1 : Differentiable ℝ p := fun u ↦ (hp_deriv1 u).differentiableAt
  have hp_deriv_eq :
      deriv p = fun u : ℝ ↦
        A * Real.cos u + Real.cos u * (∫ t in (0 : ℝ)..u, ρ t * Real.cos t) +
          Real.sin u * (∫ t in (0 : ℝ)..u, ρ t * Real.sin t) := by
    ext u
    exact (hp_deriv1 u).deriv
  have hp_deriv2 : ∀ u : ℝ, HasDerivAt (deriv p) (-p u + ρ u) u := by
    intro u
    rw [hp_deriv_eq]
    have hdA := (Real.hasDerivAt_cos u).const_mul A
    have hdB := (Real.hasDerivAt_cos u).fun_mul (hasDerivAt_integral_mul_cos hcont u)
    have hdC := (Real.hasDerivAt_sin u).fun_mul (hasDerivAt_integral_mul_sin hcont u)
    convert ((hdA.fun_add hdB).fun_add hdC) using 1
    dsimp only [p, p₀, supportParticular]
    have hsc : Real.sin u ^ 2 + Real.cos u ^ 2 = 1 := Real.sin_sq_add_cos_sq u
    calc
      -(A * Real.sin u +
            (Real.sin u * (∫ t in (0 : ℝ)..u, ρ t * Real.cos t) -
              Real.cos u * (∫ t in (0 : ℝ)..u, ρ t * Real.sin t))) + ρ u
        = -(A * Real.sin u +
              (Real.sin u * (∫ t in (0 : ℝ)..u, ρ t * Real.cos t) -
                Real.cos u * (∫ t in (0 : ℝ)..u, ρ t * Real.sin t))) +
            ρ u * (Real.sin u ^ 2 + Real.cos u ^ 2) := by rw [hsc, mul_one]
      _ = A * -Real.sin u +
            (-Real.sin u * (∫ t in (0 : ℝ)..u, ρ t * Real.cos t) +
              Real.cos u * (ρ u * Real.cos u)) +
            (Real.cos u * (∫ t in (0 : ℝ)..u, ρ t * Real.sin t) +
              Real.sin u * (ρ u * Real.sin u)) := by ring
  have hode : ∀ u : ℝ, p u + deriv (deriv p) u = ρ u := by
    intro u
    rw [(hp_deriv2 u).deriv]
    ring
  have hp_cd1_deriv : ContDiff ℝ 1 (deriv p) := by
    rw [contDiff_one_iff_deriv]
    have hderiv2_eq : deriv (deriv p) = fun u : ℝ ↦ -p u + ρ u := by
      ext u
      exact (hp_deriv2 u).deriv
    exact ⟨fun u ↦ (hp_deriv2 u).differentiableAt,
      by rw [hderiv2_eq]; exact hp_diff1.continuous.neg.add hcont⟩
  have hp_cd2 : ContDiff ℝ 2 p :=
    (contDiff_succ_iff_deriv (n := 1)).mpr ⟨hp_diff1, fun h ↦ absurd h (by decide), hp_cd1_deriv⟩
  have hp0 : p 0 = 0 := by
    simp [p, p₀, supportParticular]
  have hp_pos_Ioc_pi : ∀ u ∈ Set.Ioc 0 Real.pi, 0 < p u := by
    intro u hu
    have hp₀_pos : 0 < p₀ u := by
      dsimp only [p₀]
      rw [supportParticular_eq_integral hcont u]
      have hint_cont : Continuous fun t : ℝ ↦ ρ t * Real.sin (u - t) :=
        hcont.mul (Real.continuous_sin.comp (continuous_const.sub continuous_id))
      refine intervalIntegral.intervalIntegral_pos_of_pos_on
        (hint_cont.intervalIntegrable 0 u) (fun t ht ↦ ?_) hu.1
      refine mul_pos (hpos t) (Real.sin_pos_of_pos_of_lt_pi ?_ ?_)
      · linarith [ht.2]
      · linarith [ht.1, hu.2]
    have hsin_nonneg : 0 ≤ Real.sin u := Real.sin_nonneg_of_nonneg_of_le_pi hu.1.le hu.2
    dsimp only [p]
    linarith [mul_nonneg hA_pos.le hsin_nonneg]
  have hp_pi_pos : 0 < p Real.pi := hp_pos_Ioc_pi Real.pi ⟨Real.pi_pos, le_rfl⟩
  have hp_three_half_neg : p (3 * Real.pi / 2) < 0 := by
    have hsin_val : Real.sin (3 * Real.pi / 2) = -1 := by
      have heq : 3 * Real.pi / 2 = Real.pi / 2 + Real.pi := by ring
      rw [heq, Real.sin_add_pi, Real.sin_pi_div_two]
    dsimp only [p, A]
    rw [hsin_val]
    linarith [le_max_right (0 : ℝ) (p₀ (3 * Real.pi / 2))]
  let b : ℝ := 3 * Real.pi / 2
  have hpi_lt_b : Real.pi < b := by dsimp only [b]; linarith [Real.pi_pos]
  let Z : Set ℝ := {u ∈ Set.Icc Real.pi b | p u = 0}
  have hZ_closed : IsClosed Z :=
    isClosed_Icc.inter (isClosed_singleton.preimage hp_diff1.continuous)
  have hZ_nonempty : Z.Nonempty := by
    have h0_mem : (0 : ℝ) ∈ Set.Icc (p b) (p Real.pi) :=
      ⟨hp_three_half_neg.le, hp_pi_pos.le⟩
    obtain ⟨c, hc_mem, hc_eq⟩ :=
      intermediate_value_Icc' hpi_lt_b.le hp_diff1.continuous.continuousOn h0_mem
    exact ⟨c, hc_mem, hc_eq⟩
  have hZ_bdd : BddBelow Z := ⟨Real.pi, fun _ hu ↦ hu.1.1⟩
  let u₁ : ℝ := sInf Z
  have hu₁_mem : u₁ ∈ Z := hZ_closed.csInf_mem hZ_nonempty hZ_bdd
  have hu₁_eq : p u₁ = 0 := hu₁_mem.2
  have hpi_lt_u₁ : Real.pi < u₁ := by
    refine hu₁_mem.1.1.lt_of_ne fun heq ↦ ?_
    rw [← heq] at hu₁_eq
    linarith
  refine ⟨p, u₁, hpi_lt_u₁, hp_cd2, hp0, hu₁_eq, fun u hu ↦ ?_, hode⟩
  by_cases hle_pi : u ≤ Real.pi
  · exact hp_pos_Ioc_pi u ⟨hu.1, hle_pi⟩
  · replace hlt_pi : Real.pi < u := not_le.mp hle_pi
    by_contra hnot_pos
    replace hnot_pos : p u ≤ 0 := not_lt.mp hnot_pos
    have h0_mem : (0 : ℝ) ∈ Set.Icc (p u) (p Real.pi) := ⟨hnot_pos, hp_pi_pos.le⟩
    obtain ⟨w, hw_mem, hw_eq⟩ :=
      intermediate_value_Icc' hlt_pi.le hp_diff1.continuous.continuousOn h0_mem
    have hw_Z : w ∈ Z := ⟨⟨hw_mem.1, hw_mem.2.trans (hu.2.le.trans hu₁_mem.1.2)⟩, hw_eq⟩
    have hu₁_le_w : u₁ ≤ w := csInf_le hZ_bdd hw_Z
    linarith [hw_mem.2, hu.2]

/-- Homogeneous boundary solution to eq. (6) (Section 1.2 footnote, lines 234–237):
$p(u) = \frac{a_0}{\sin \phi} \sin u$ satisfies $p(u) + p''(u) = 0$ identically and samples at
$u = (k + 1)\phi$ to Hurwitz's degenerate sequence `hurwitzDegenerateSeq a₀ φ k`. -/
theorem hurwitzDegenerateSeq_support_ode_zero {a₀ φ : ℝ} (hsin : Real.sin φ ≠ 0) :
    let p := fun u : ℝ ↦ (a₀ / Real.sin φ) * Real.sin u
    (∀ u : ℝ, p u + deriv (deriv p) u = 0) ∧
      (∀ k : ℕ, p ((k + 1 : ℝ) * φ) = hurwitzDegenerateSeq a₀ φ k) := by
  intro p
  refine ⟨fun u ↦ ?_, fun k ↦ mul_right_cancel₀ hsin ?_⟩
  · have hderiv1 : deriv p = fun x : ℝ ↦ (a₀ / Real.sin φ) * Real.cos x := by
      ext x
      have hd : HasDerivAt p ((a₀ / Real.sin φ) * Real.cos x) x :=
        (Real.hasDerivAt_sin x).const_mul (a₀ / Real.sin φ)
      exact hd.deriv
    have hderiv2 : deriv (deriv p) u = (a₀ / Real.sin φ) * (-Real.sin u) := by
      rw [hderiv1]
      have hd : HasDerivAt (fun x : ℝ ↦ (a₀ / Real.sin φ) * Real.cos x)
          ((a₀ / Real.sin φ) * (-Real.sin u)) u :=
        (Real.hasDerivAt_cos u).const_mul (a₀ / Real.sin φ)
      exact hd.deriv
    rw [hderiv2]
    dsimp only [p]
    ring
  · change ((a₀ / Real.sin φ) * Real.sin ((k + 1 : ℝ) * φ)) * Real.sin φ =
      hurwitzDegenerateSeq a₀ φ k * Real.sin φ
    rfl

private lemma deriv_nonpos_of_pos_on_Ioo' {p : ℝ → ℝ} {u₁ : ℝ} (hu₁ : 0 < u₁)
    (hdiff : DifferentiableAt ℝ p u₁) (hp_u₁ : p u₁ = 0)
    (hp_pos : ∀ u ∈ Set.Ioo 0 u₁, 0 < p u) :
    deriv p u₁ ≤ 0 := by
  have htend := hdiff.hasDerivAt.tendsto_slope_zero_left
  have hev : ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Iio 0), t⁻¹ * (p (u₁ + t) - p u₁) ≤ 0 := by
    have h1 : Set.Iio (0 : ℝ) ∈ nhdsWithin 0 (Set.Iio 0) := self_mem_nhdsWithin
    have h2 : Set.Ioo (-u₁) 0 ∈ nhdsWithin 0 (Set.Iio 0) :=
      Ioo_mem_nhdsLT (neg_lt_zero.mpr hu₁)
    filter_upwards [Filter.inter_mem h1 h2] with t ⟨ht0, htu₁, _⟩
    have hmem : u₁ + t ∈ Set.Ioo 0 u₁ := ⟨by linarith, by linarith⟩
    rw [hp_u₁, sub_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (inv_nonpos.mpr ht0.le) (hp_pos (u₁ + t) hmem).le
  exact le_of_tendsto htend (hev.mono fun t ht ↦ by simpa [smul_eq_mul] using ht)

/-- Nonnegative support-function solution theorem (Section 1.2 footnote, lines 230–234): if
`p(u) + p''(u) ≥ 0` on `(0, u₁)` with `p(0) = p(u₁) = 0` and `p > 0` on `(0, u₁)`, then
`a k = p ((k + 1) * φ)` solves `HurwitzWeakSystemSolution φ a n` whenever `0 < φ < π / 2` and
`(n + 1) * φ < u₁ ≤ (n + 2) * φ`. -/
theorem hurwitzWeakSystemSolution_of_support_ode_nonneg {p : ℝ → ℝ} {u₁ : ℝ} (hu₁ : 0 < u₁)
    (hp : ContDiff ℝ 2 p) (hp0 : p 0 = 0) (hp_u₁ : p u₁ = 0)
    (hp_pos : ∀ u ∈ Set.Ioo 0 u₁, 0 < p u)
    (hode : ∀ u ∈ Set.Ioo 0 u₁, 0 ≤ p u + deriv (deriv p) u)
    {φ : ℝ} (hφ0 : 0 < φ) (hφ2 : φ < Real.pi / 2) {n : ℕ}
    (hn1 : (n + 1 : ℝ) * φ < u₁) (hn2 : u₁ ≤ (n + 2 : ℝ) * φ) :
    HurwitzWeakSystemSolution φ (fun k ↦ p ((k + 1 : ℝ) * φ)) n := by
  have hp_cont : Continuous p := hp.continuous
  have hp2_cont : Continuous (deriv (deriv p)) := (hp.deriv' (n := 1)).continuous_deriv (le_refl 1)
  have hode_closure : ∀ u ∈ Set.Icc 0 u₁, 0 ≤ p u + deriv (deriv p) u := by
    intro u hu
    have hclo : u ∈ closure (Set.Ioo 0 u₁) := by
      rw [closure_Ioo hu₁.ne]
      exact hu
    exact continuousWithinAt_const.closure_le hclo
      ((hp_cont.add hp2_cont).continuousAt.continuousWithinAt) (fun y hy ↦ hode y hy)
  refine ⟨?_, ?_⟩
  · intro k hk
    refine hp_pos ((k + 1 : ℝ) * φ) ⟨mul_pos (by positivity) hφ0, ?_⟩
    have hle : (k + 1 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast Nat.succ_le_succ hk
    nlinarith
  · intro k hk
    by_cases hkn : k < n
    · let u : ℝ := (k + 1 : ℝ) * φ
      have hdiff_eq : hurwitzDiffSeq φ (fun j ↦ p ((j + 1 : ℝ) * φ)) n k =
          p (u - φ) + p (u + φ) - 2 * p u * Real.cos φ := by
        rcases eq_or_ne k 0 with rfl | hk0
        · have hn_pos : 1 ≤ n := by omega
          rw [hurwitzDiffSeq_zero_of_pos φ _ hn_pos]
          have hu0 : u - φ = 0 := by dsimp only [u]; ring
          have hu1 : u + φ = ((1 : ℕ) + 1 : ℝ) * φ := by dsimp only [u]; norm_num; ring
          rw [hu0, hu1, hp0]
          ring
        · rw [hurwitzDiffSeq_interior φ _ (Nat.pos_of_ne_zero hk0) hkn]
          have hum : u - φ = ((k - 1 : ℕ) + 1 : ℝ) * φ := by
            have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)
            have hk1' : ((k - 1 : ℕ) + 1 : ℝ) = (k : ℝ) := by exact_mod_cast hk1
            rw [hk1']; dsimp only [u]; ring
          have hup : u + φ = ((k + 1 : ℕ) + 1 : ℝ) * φ := by
            dsimp only [u]; push_cast; ring
          rw [hum, hup]
      rw [hdiff_eq, support_second_diff_eq_integral hp u hφ0]
      refine intervalIntegral.integral_nonneg (by linarith) fun s hs ↦ ?_
      have hus_mem : u + s ∈ Set.Icc 0 u₁ := by
        dsimp only [u]
        have h0 : 0 ≤ (k : ℝ) * φ := mul_nonneg (Nat.cast_nonneg k) hφ0.le
        have hle : (k + 2 : ℝ) ≤ (n + 1 : ℝ) := by exact_mod_cast (show k + 2 ≤ n + 1 by omega)
        exact ⟨by linarith [hs.1], by nlinarith [hs.2]⟩
      have hsin_nonneg : 0 ≤ Real.sin (φ - |s|) := by
        refine Real.sin_nonneg_of_nonneg_of_le_pi ?_ ?_
        · linarith [abs_le.mpr hs]
        · linarith [abs_nonneg s, Real.pi_pos, hφ2]
      exact mul_nonneg (hode_closure (u + s) hus_mem) hsin_nonneg
    · have hkeq : k = n := by omega
      subst hkeq
      let u : ℝ := (k + 1 : ℝ) * φ
      let δ : ℝ := u₁ - u
      have hδ_pos : 0 < δ := by dsimp only [δ, u]; linarith
      have hδ_le : δ ≤ φ := by dsimp only [δ, u]; linarith
      have huδ : u + δ = u₁ := by dsimp only [δ]; ring
      have hderiv_right : ∀ a b : ℝ,
          (∫ t in a..b, (p (u + t) + deriv (deriv p) (u + t)) * Real.sin (φ - t)) =
            (deriv p (u + b) * Real.sin (φ - b) + p (u + b) * Real.cos (φ - b)) -
              (deriv p (u + a) * Real.sin (φ - a) + p (u + a) * Real.cos (φ - a)) := by
        intro a b
        have hp1 := hp.differentiable (by decide)
        have hp2 := hp.differentiable_deriv_two
        have hc : Continuous fun t : ℝ ↦
            (p (u + t) + deriv (deriv p) (u + t)) * Real.sin (φ - t) :=
          ((hp_cont.comp (continuous_const.add continuous_id)).add
            (hp2_cont.comp (continuous_const.add continuous_id))).mul
            (Real.continuous_sin.comp (continuous_const.sub continuous_id))
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x : ℝ ↦ deriv p (u + x) * Real.sin (φ - x) + p (u + x) * Real.cos (φ - x))
          (fun t _ ↦ ?_) (hc.intervalIntegrable a b)
        have h_arg : HasDerivAt (fun x : ℝ ↦ u + x) 1 t := (hasDerivAt_id t).const_add u
        have h_sub : HasDerivAt (fun x : ℝ ↦ φ - x) (-1) t := (hasDerivAt_id t).const_sub φ
        have hd := (((hp2 (u + t)).hasDerivAt.comp t h_arg).fun_mul
          ((Real.hasDerivAt_sin (φ - t)).comp t h_sub)).fun_add
          (((hp1 (u + t)).hasDerivAt.comp t h_arg).fun_mul
            ((Real.hasDerivAt_cos (φ - t)).comp t h_sub))
        dsimp only [Function.comp] at hd
        convert hd using 1
        ring
      have hderiv_left : ∀ a b : ℝ,
          (∫ t in a..b, (p (u + t) + deriv (deriv p) (u + t)) * Real.sin (φ + t)) =
            (deriv p (u + b) * Real.sin (φ + b) - p (u + b) * Real.cos (φ + b)) -
              (deriv p (u + a) * Real.sin (φ + a) - p (u + a) * Real.cos (φ + a)) := by
        intro a b
        have hp1 := hp.differentiable (by decide)
        have hp2 := hp.differentiable_deriv_two
        have hc : Continuous fun t : ℝ ↦
            (p (u + t) + deriv (deriv p) (u + t)) * Real.sin (φ + t) :=
          ((hp_cont.comp (continuous_const.add continuous_id)).add
            (hp2_cont.comp (continuous_const.add continuous_id))).mul
            (Real.continuous_sin.comp (continuous_const.add continuous_id))
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun x : ℝ ↦ deriv p (u + x) * Real.sin (φ + x) - p (u + x) * Real.cos (φ + x))
          (fun t _ ↦ ?_) (hc.intervalIntegrable a b)
        have h_arg : HasDerivAt (fun x : ℝ ↦ u + x) 1 t := (hasDerivAt_id t).const_add u
        have h_add : HasDerivAt (fun x : ℝ ↦ φ + x) 1 t := (hasDerivAt_id t).const_add φ
        have hd := (((hp2 (u + t)).hasDerivAt.comp t h_arg).fun_mul
          ((Real.hasDerivAt_sin (φ + t)).comp t h_add)).fun_sub
          (((hp1 (u + t)).hasDerivAt.comp t h_arg).fun_mul
            ((Real.hasDerivAt_cos (φ + t)).comp t h_add))
        dsimp only [Function.comp] at hd
        convert hd using 1
        ring
      have hleft_nonneg :
          0 ≤ ∫ t in (-φ)..(0 : ℝ), (p (u + t) + deriv (deriv p) (u + t)) * Real.sin (φ + t) := by
        refine intervalIntegral.integral_nonneg (by linarith) fun t ht ↦ ?_
        have hus_mem : u + t ∈ Set.Icc 0 u₁ := by
          dsimp only [u]
          have h0 : 0 ≤ (k : ℝ) * φ := mul_nonneg (Nat.cast_nonneg k) hφ0.le
          exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
        have hsin_nonneg : 0 ≤ Real.sin (φ + t) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.1])
            (by linarith [ht.2, Real.pi_pos, hφ2])
        exact mul_nonneg (hode_closure (u + t) hus_mem) hsin_nonneg
      have hright_nonneg :
          0 ≤ ∫ t in (0 : ℝ)..δ, (p (u + t) + deriv (deriv p) (u + t)) * Real.sin (φ - t) := by
        refine intervalIntegral.integral_nonneg hδ_pos.le fun t ht ↦ ?_
        have hus_mem : u + t ∈ Set.Icc 0 u₁ := by
          dsimp only [u, δ] at ht ⊢
          have hk1 : 0 < (k + 1 : ℝ) := by positivity
          exact ⟨by linarith [ht.1, mul_pos hk1 hφ0], by linarith [ht.2]⟩
        have hsin_nonneg : 0 ≤ Real.sin (φ - t) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [ht.2])
            (by linarith [ht.1, Real.pi_pos, hφ2])
        exact mul_nonneg (hode_closure (u + t) hus_mem) hsin_nonneg
      have hsum_int :
          (∫ t in (-φ)..(0 : ℝ), (p (u + t) + deriv (deriv p) (u + t)) * Real.sin (φ + t)) +
            (∫ t in (0 : ℝ)..δ, (p (u + t) + deriv (deriv p) (u + t)) * Real.sin (φ - t)) =
            (p (u - φ) - 2 * p u * Real.cos φ) + deriv p u₁ * Real.sin (φ - δ) := by
        rw [hderiv_left (-φ) 0, hderiv_right 0 δ, show u + -φ = u - φ from sub_eq_add_neg u φ,
          huδ, hp_u₁]
        simp only [add_zero, add_neg_cancel, Real.sin_zero, mul_zero, Real.cos_zero, mul_one,
          sub_zero, zero_sub]
        ring
      have hbase_eq : hurwitzDiffSeq φ (fun j ↦ p ((j + 1 : ℝ) * φ)) k k =
          p (u - φ) - 2 * p u * Real.cos φ := by
        rcases eq_or_ne k 0 with rfl | hk0
        · rw [hurwitzDiffSeq_zero_zero]
          have hu0 : u - φ = 0 := by dsimp only [u]; ring
          rw [hu0, hp0]
          ring
        · rw [hurwitzDiffSeq_last_of_pos φ _ (Nat.one_le_iff_ne_zero.mpr hk0)]
          have hum : u - φ = ((k - 1 : ℕ) + 1 : ℝ) * φ := by
            have hk1 : k - 1 + 1 = k := Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hk0)
            have hk1' : ((k - 1 : ℕ) + 1 : ℝ) = (k : ℝ) := by exact_mod_cast hk1
            rw [hk1']; dsimp only [u]; ring
          rw [hum]
      have hdp_nonpos : deriv p u₁ ≤ 0 :=
        deriv_nonpos_of_pos_on_Ioo' hu₁ ((hp.differentiable (by decide)) u₁) hp_u₁ hp_pos
      have hsin_nonneg : 0 ≤ Real.sin (φ - δ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos, hφ2])
      rw [hbase_eq]
      linarith [mul_nonpos_of_nonpos_of_nonneg hdp_nonpos hsin_nonneg]

/-- Nonnegative boundary necessity for eq. (6) (Section 1.2 footnote, lines 230–234): if
`p(u) + p''(u) ≥ 0` on `(0, u₁)` with `p(0) = p(u₁) = 0` and `p > 0` on `(0, u₁)`, then
`Real.pi ≤ u₁`. -/
theorem pi_le_of_support_ode_nonneg {p : ℝ → ℝ} {u₁ : ℝ} (hu₁ : 0 < u₁) (hp : ContDiff ℝ 2 p)
    (hp0 : p 0 = 0) (hp_u₁ : p u₁ = 0) (hp_pos : ∀ u ∈ Set.Ioo 0 u₁, 0 < p u)
    (hode : ∀ u ∈ Set.Ioo 0 u₁, 0 ≤ p u + deriv (deriv p) u) :
    Real.pi ≤ u₁ := by
  obtain ⟨n, hn⟩ := exists_nat_gt (2 * u₁ / Real.pi)
  have hden_pos : (0 : ℝ) < (n + 2 : ℝ) := by positivity
  let φ : ℝ := u₁ / (n + 2 : ℝ)
  have hφ0 : 0 < φ := div_pos hu₁ hden_pos
  have hφ2 : φ < Real.pi / 2 := by
    have hmul : 2 * u₁ < (n : ℝ) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp hn
    dsimp only [φ]
    rw [div_lt_div_iff₀ hden_pos two_pos]
    nlinarith [Real.pi_pos]
  have hn2 : (n + 2 : ℝ) * φ = u₁ := mul_div_cancel₀ u₁ hden_pos.ne'
  have hn1 : (n + 1 : ℝ) * φ < u₁ := by nlinarith
  have hweak := hurwitzWeakSystemSolution_of_support_ode_nonneg hu₁ hp hp0 hp_u₁ hp_pos hode
    hφ0 hφ2 hn1 hn2.ge
  rw [← hn2]
  exact (exists_hurwitzWeakSystemSolution_iff hφ0 hφ2 n).mp ⟨_, hweak⟩

end SupportODEExistence

end Papers.arxiv_2401_11693
