module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. P. Burskii, "On differential operators
   and linear differential equations on torus", arXiv:2407.01632,
   https://arxiv.org/abs/2407.01632. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_01632.FunctionSpaces

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Periodic Mizohata Equation and General Differential-Trigonometric Equations on the 2-Torus

Formalization under standard Lean axioms of Sections 2.2–2.3 of V. P. Burskii, "On
differential operators and linear differential equations on torus" (`arXiv:2407.01632`).

## Main declarations

* `shiftFourier`, `reflectX1`, `IsEvenX1`, `IsOddX1`, `trigPolyEval`, `pair1D`, `exp1D`,
  `x1Slice`, `x2Slice`, `slicePairX1`, `slicePairX2`, `inv_two_pi_integral_trigPolyEval_mul_cexp`:
  Fourier shifts, $x_1$-parity, 1D coordinate slice pairings, and $[0, 2\pi]$ orthogonality.
* `mizohataOp`, `MemExpFactorialDual`, `mFourierCoeff_mizohata_toTorusSobolev`: periodic Mizohata
  operator $\partial_{x_1} + i \sin(x_1)\,\partial_{x_2}$, `UnitAddTorus.TorusSobolev` bridge, and
  exponential-factorial duals.
* `prop2_existsUnique_formal`, `prop2_counterexample_mean_obstruction`,
  `prop2_counterexample_not_memFactorialDual`, `prop2_counterexample_hNegInfty_unbounded_x2`,
  `prop2_repaired_sobolev`, `prop2_repaired_nonneg`, `prop2_repaired_hNegInfty`: inhomogeneous
  Mizohata counterexamples and sharp solvability/growth estimates.
* `prop3_isEvenX1_and_unique`, `prop3_existsUnique_of_slices`,
  `prop3_counterexample_not_memFactorialDual`, `prop3_repaired_expFactorialDual`: homogeneous
  Mizohata parity, uniqueness, growth counterexample, and $2^{|k_1|}|k_1|!$ estimate.
* `trigBox`, `genTrigOp`, `HasNoIntRoot`, `prop4_counterexample_cols`,
  `prop4_counterexample_rows`, `prop4_counterexample_two_two`, `prop4_repaired_zero_of_slices`,
  `prop4_repaired_unique`, `prop4_repaired_existsUnique`, `prop4_small_degree_true`: general
  differential-trigonometric operators, counterexamples for $s_1 \ge 2$ or $s_2 \ge 2$, and sharp
  existence/uniqueness from $2 s_1$ columns and $2 s_2$ rows.

## Source correspondence & errata

* `main.tex` (Sections 2.2–2.3, lines 254–392): `\eqref{(2)}`–
  `\eqref{(35)}`, `\label{St2}`, `\label{St3}`, `\label{Asum}`, `\label{St4}`.
* `\eqref{(3)}` omits $i$; `\eqref{(35)}` omits `+` and prints $k_2 - 1$ for $k_1 - 1$; Section
  2.2's pairing mixes 1D/2D indices, conjugates at $-m$, and omits $(2\pi)^{-1}$.
* `\label{St2}` omits $f_{0,0} = 0$, misses $2^{|k_1|}$ at $k_2 = \pm 1$, and misses polynomial
  $k_2$-growth for $f \in H^{-\infty} \setminus H^0$; `\label{St3}` also misses $2^{|k_1|}$.
* `\label{St4}` requires $2 s^1$ columns and $2 s^2$ rows with `[0, 2 s^1) × [0, 2 s^2)`
  compatibility; `s^1 + 1` columns and `s^2 + 1` rows fail when `s^1 ≥ 2` or `s^2 ≥ 2`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Interval

namespace Papers.arxiv_2407_01632

private theorem vec2_zero {α : Type*} (a b : α) : (![a, b] : Fin 2 → α) 0 = a := rfl
private theorem vec2_one {α : Type*} (a b : α) : (![a, b] : Fin 2 → α) 1 = b := rfl

private theorem eq_zero_of_neg_eq_complex {z : ℂ} (h : -z = z) : z = 0 :=
  (mul_eq_zero.1 (by linear_combination -h : (2 : ℂ) * z = 0)).resolve_left two_ne_zero

/-! ### 1. Fourier Shifts, $x_1$-Parity, and Coordinate Slice Pairings -/

section ShiftsParityAndSlices

/-- Frequency shift `(shiftFourier n u) k = u (k - n)`. -/
def shiftFourier (n : Fin 2 → ℤ) (u : FormalSeries) : FormalSeries := fun k ↦ u (k - n)
/-- Definitional unfolding of `shiftFourier`. -/
theorem shiftFourier_def (n : Fin 2 → ℤ) (u : FormalSeries) :
    shiftFourier n u = fun k ↦ u (k - n) := by rfl
/-- Pointwise evaluation of `shiftFourier`. -/
@[simp] theorem shiftFourier_apply (n : Fin 2 → ℤ) (u : FormalSeries) (k : Fin 2 → ℤ) :
    shiftFourier n u k = u (k - n) := by rfl
/-- Shifting by `0` is the identity. -/
@[simp] theorem shiftFourier_zero (u : FormalSeries) : shiftFourier 0 u = u :=
  funext fun k ↦ by simp only [shiftFourier_apply, sub_zero]
/-- Composition law for `shiftFourier`. -/
theorem shiftFourier_add_shift (n₁ n₂ : Fin 2 → ℤ) (u : FormalSeries) :
    shiftFourier (n₁ + n₂) u = shiftFourier n₁ (shiftFourier n₂ u) :=
  funext fun k ↦ by simp only [shiftFourier_apply, sub_sub]
/-- Additivity of `shiftFourier`. -/
theorem shiftFourier_add (n : Fin 2 → ℤ) (u v : FormalSeries) :
    shiftFourier n (u + v) = shiftFourier n u + shiftFourier n v := funext fun _ ↦ rfl
/-- Subtraction compatibility of `shiftFourier`. -/
theorem shiftFourier_sub (n : Fin 2 → ℤ) (u v : FormalSeries) :
    shiftFourier n (u - v) = shiftFourier n u - shiftFourier n v := funext fun _ ↦ rfl
/-- Homogeneity of `shiftFourier`. -/
theorem shiftFourier_smul (n : Fin 2 → ℤ) (c : ℂ) (u : FormalSeries) :
    shiftFourier n (c • u) = c • shiftFourier n u := funext fun _ ↦ rfl

/-- Compatibility between `UnitAddTorus.mulCharSobolev` and `shiftFourier`. -/
theorem mFourierCoeff_mulCharSobolev_toTorusSobolev (m : ℕ) (n : Fin 2 → ℤ)
    (u : RealSobolev (m : ℝ)) (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff (UnitAddTorus.mulCharSobolev 2 (2 * Real.pi) m n
      (toTorusSobolev m u)).val k = shiftFourier n u.coeff k := by
  rw [UnitAddTorus.mFourierCoeff_mulCharSobolev, mFourierCoeff_toTorusSobolev, shiftFourier_apply]

/-- Reflection `(k₀, k₁) ↦ (-k₀, k₁)` in the first coordinate. -/
def reflectX1 (k : Fin 2 → ℤ) : Fin 2 → ℤ := ![-k 0, k 1]
/-- Definitional unfolding of `reflectX1`. -/
theorem reflectX1_def (k : Fin 2 → ℤ) : reflectX1 k = ![-k 0, k 1] := by rfl
/-- Zero-th coordinate of `reflectX1`. -/
@[simp] theorem reflectX1_zero (k : Fin 2 → ℤ) : reflectX1 k 0 = -k 0 := by
  rw [reflectX1_def, vec2_zero]
/-- First coordinate of `reflectX1`. -/
@[simp] theorem reflectX1_one (k : Fin 2 → ℤ) : reflectX1 k 1 = k 1 := by
  rw [reflectX1_def, vec2_one]
/-- Action of `reflectX1` on `![a, b]`. -/
@[simp] theorem reflectX1_mk (a b : ℤ) : reflectX1 ![a, b] = ![-a, b] := by
  ext i; fin_cases i <;> simp
/-- `reflectX1` is an involution. -/
@[simp] theorem reflectX1_reflectX1 (k : Fin 2 → ℤ) : reflectX1 (reflectX1 k) = k := by
  ext i; fin_cases i <;> simp
/-- `reflectX1 0 = 0`. -/
@[simp] theorem reflectX1_zero_vec : reflectX1 0 = 0 := by ext i; fin_cases i <;> simp

/-- Evenness in `x₁`: `u (-k₀, k₁) = u (k₀, k₁)`. -/
def IsEvenX1 (u : FormalSeries) : Prop := ∀ k : Fin 2 → ℤ, u (reflectX1 k) = u k
/-- Oddness in `x₁`: `u (-k₀, k₁) = -u (k₀, k₁)`. -/
def IsOddX1 (u : FormalSeries) : Prop := ∀ k : Fin 2 → ℤ, u (reflectX1 k) = -u k
/-- Definitional unfolding of `IsEvenX1`. -/
theorem isEvenX1_def (u : FormalSeries) :
    IsEvenX1 u ↔ ∀ k : Fin 2 → ℤ, u (reflectX1 k) = u k := by rfl
/-- Characterization of `IsEvenX1`. -/
@[simp, grind =] theorem isEvenX1_iff (u : FormalSeries) :
    IsEvenX1 u ↔ ∀ k : Fin 2 → ℤ, u (reflectX1 k) = u k := by rfl
/-- Definitional unfolding of `IsOddX1`. -/
theorem isOddX1_def (u : FormalSeries) :
    IsOddX1 u ↔ ∀ k : Fin 2 → ℤ, u (reflectX1 k) = -u k := by rfl
/-- Characterization of `IsOddX1`. -/
@[simp, grind =] theorem isOddX1_iff (u : FormalSeries) :
    IsOddX1 u ↔ ∀ k : Fin 2 → ℤ, u (reflectX1 k) = -u k := by rfl

/-- Coordinatewise characterization of `IsEvenX1`. -/
theorem isEvenX1_iff_coords (u : FormalSeries) : IsEvenX1 u ↔ ∀ a b : ℤ, u ![-a, b] = u ![a, b] :=
  ⟨fun hu a b ↦ by simpa [reflectX1_mk] using hu ![a, b], fun h k ↦ by
    have hk : k = ![k 0, k 1] := by ext i; fin_cases i <;> rfl
    simpa [← reflectX1_def, ← hk] using h (k 0) (k 1)⟩
/-- Coordinatewise characterization of `IsOddX1`. -/
theorem isOddX1_iff_coords (u : FormalSeries) : IsOddX1 u ↔ ∀ a b : ℤ, u ![-a, b] = -u ![a, b] :=
  ⟨fun hu a b ↦ by simpa [reflectX1_mk] using hu ![a, b], fun h k ↦ by
    have hk : k = ![k 0, k 1] := by ext i; fin_cases i <;> rfl
    simpa [← reflectX1_def, ← hk] using h (k 0) (k 1)⟩
/-- An `x₁`-odd formal series vanishes along `k₀ = 0`. -/
theorem IsOddX1.apply_zero_left {u : FormalSeries} (hu : IsOddX1 u) (b : ℤ) : u ![0, b] = 0 :=
  eq_zero_of_neg_eq_complex (by simpa using ((isOddX1_iff_coords u).1 hu 0 b).symm)

/-- Evaluation of a finite trigonometric polynomial `∑ k ∈ S, u k e^{i (k₀ x₁ + k₁ x₂)}`. -/
def trigPolyEval (S : Finset (Fin 2 → ℤ)) (u : FormalSeries) (x₁ x₂ : ℝ) : ℂ :=
  ∑ k ∈ S, u k * Complex.exp (Complex.I * ((k 0 : ℂ) * x₁ + (k 1 : ℂ) * x₂))
/-- Definitional unfolding of `trigPolyEval`. -/
theorem trigPolyEval_def (S : Finset (Fin 2 → ℤ)) (u : FormalSeries) (x₁ x₂ : ℝ) :
    trigPolyEval S u x₁ x₂ =
      ∑ k ∈ S, u k * Complex.exp (Complex.I * ((k 0 : ℂ) * x₁ + (k 1 : ℂ) * x₂)) := by rfl

/-- An `x₁`-even formal series defines a trigonometric polynomial even in `x₁`. -/
theorem trigPolyEval_neg_x1_of_isEvenX1 {S : Finset (Fin 2 → ℤ)}
    (hS : ∀ k ∈ S, reflectX1 k ∈ S) {u : FormalSeries} (hu : IsEvenX1 u) (x₁ x₂ : ℝ) :
    trigPolyEval S u (-x₁) x₂ = trigPolyEval S u x₁ x₂ := by
  refine Finset.sum_bij (fun k _ ↦ reflectX1 k) (fun k hk ↦ hS k hk)
    (fun _ _ _ _ h ↦ by simpa using congrArg reflectX1 h)
    (fun k hk ↦ ⟨reflectX1 k, hS k hk, reflectX1_reflectX1 k⟩) fun k _ ↦ ?_
  rw [hu k, reflectX1_zero, reflectX1_one]; push_cast; ring_nf

/-- An `x₁`-odd formal series defines a trigonometric polynomial odd in `x₁`. -/
theorem trigPolyEval_neg_x1_of_isOddX1 {S : Finset (Fin 2 → ℤ)}
    (hS : ∀ k ∈ S, reflectX1 k ∈ S) {u : FormalSeries} (hu : IsOddX1 u) (x₁ x₂ : ℝ) :
    trigPolyEval S u (-x₁) x₂ = -trigPolyEval S u x₁ x₂ := by
  rw [trigPolyEval_def, trigPolyEval_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_bij (fun k _ ↦ reflectX1 k) (fun k hk ↦ hS k hk)
    (fun _ _ _ _ h ↦ by simpa using congrArg reflectX1 h)
    (fun k hk ↦ ⟨reflectX1 k, hS k hk, reflectX1_reflectX1 k⟩) fun k _ ↦ ?_
  rw [hu k, reflectX1_zero, reflectX1_one, neg_mul]; push_cast; ring_nf

/-- One-dimensional sesquilinear Fourier pairing `∑' m : ℤ, f m * star (g m)`. -/
def pair1D (f g : ℤ → ℂ) : ℂ := ∑' m : ℤ, f m * star (g m)
/-- Definitional unfolding of `pair1D`. -/
theorem pair1D_def (f g : ℤ → ℂ) : pair1D f g = ∑' m : ℤ, f m * star (g m) := by rfl
/-- Fourier coefficient sequence of `e^{i p t}`. -/
def exp1D (p : ℤ) : ℤ → ℂ := Pi.single p 1
/-- Definitional unfolding of `exp1D`. -/
theorem exp1D_def (p : ℤ) : exp1D p = Pi.single p 1 := by rfl
/-- Evaluation of `exp1D`. -/
@[simp] theorem exp1D_apply (p m : ℤ) : exp1D p m = if m = p then 1 else 0 := Pi.single_apply ..
/-- Pairing a 1D series against `exp1D p` extracts its `p`-th coefficient. -/
@[simp] theorem pair1D_exp1D (f : ℤ → ℂ) (p : ℤ) : pair1D f (exp1D p) = f p := by
  rw [pair1D_def]; exact (tsum_eq_single p fun _ hm ↦ by simp [hm]).trans (by simp)

/-- Extraction of the `p`-th $x_1$-slice `k₂ ↦ u (p, k₂)`. -/
def x1Slice (u : FormalSeries) (p : ℤ) : ℤ → ℂ := fun k₂ ↦ u ![p, k₂]
/-- Definitional unfolding of `x1Slice`. -/
theorem x1Slice_def (u : FormalSeries) (p : ℤ) : x1Slice u p = fun k₂ ↦ u ![p, k₂] := by rfl
/-- Pointwise evaluation of `x1Slice`. -/
@[simp] theorem x1Slice_apply (u : FormalSeries) (p k₂ : ℤ) : x1Slice u p k₂ = u ![p, k₂] := by rfl
/-- Extraction of the `q`-th $x_2$-slice `k₁ ↦ u (k₁, q)`. -/
def x2Slice (u : FormalSeries) (q : ℤ) : ℤ → ℂ := fun k₁ ↦ u ![k₁, q]
/-- Definitional unfolding of `x2Slice`. -/
theorem x2Slice_def (u : FormalSeries) (q : ℤ) : x2Slice u q = fun k₁ ↦ u ![k₁, q] := by rfl
/-- Pointwise evaluation of `x2Slice`. -/
@[simp] theorem x2Slice_apply (u : FormalSeries) (q k₁ : ℤ) : x2Slice u q k₁ = u ![k₁, q] := by rfl
/-- `x1Slice` of `0`. -/
@[simp] theorem x1Slice_zero (p : ℤ) : x1Slice 0 p = 0 := funext fun _ ↦ rfl
/-- `x1Slice` of `u - v`. -/
@[simp] theorem x1Slice_sub (u v : FormalSeries) (p : ℤ) :
    x1Slice (u - v) p = x1Slice u p - x1Slice v p := funext fun _ ↦ rfl
/-- `x2Slice` of `0`. -/
@[simp] theorem x2Slice_zero (q : ℤ) : x2Slice 0 q = 0 := funext fun _ ↦ rfl
/-- `x2Slice` of `u - v`. -/
@[simp] theorem x2Slice_sub (u v : FormalSeries) (q : ℤ) :
    x2Slice (u - v) q = x2Slice u q - x2Slice v q := funext fun _ ↦ rfl

/-- Normalized 1D Fourier pairing along `x₁`: `∑' m, u (m, k₂) * star (v m)`. -/
def slicePairX1 (u : FormalSeries) (v : ℤ → ℂ) : ℤ → ℂ :=
  fun k₂ ↦ ∑' m : ℤ, u ![m, k₂] * star (v m)
/-- Definitional unfolding of `slicePairX1`. -/
theorem slicePairX1_def (u : FormalSeries) (v : ℤ → ℂ) :
    slicePairX1 u v = fun k₂ ↦ ∑' m : ℤ, u ![m, k₂] * star (v m) := by rfl
/-- Normalized 1D Fourier pairing along `x₂`: `∑' n, u (k₁, n) * star (v n)`. -/
def slicePairX2 (u : FormalSeries) (v : ℤ → ℂ) : ℤ → ℂ :=
  fun k₁ ↦ ∑' n : ℤ, u ![k₁, n] * star (v n)
/-- Definitional unfolding of `slicePairX2`. -/
theorem slicePairX2_def (u : FormalSeries) (v : ℤ → ℂ) :
    slicePairX2 u v = fun k₁ ↦ ∑' n : ℤ, u ![k₁, n] * star (v n) := by rfl
/-- Pairing `u` along `x₁` against `exp1D p` yields `x1Slice u p`. -/
@[simp] theorem slicePairX1_exp1D (u : FormalSeries) (p : ℤ) :
    slicePairX1 u (exp1D p) = x1Slice u p := funext fun k₂ ↦ pair1D_exp1D (fun m ↦ u ![m, k₂]) p
/-- Pairing `u` along `x₂` against `exp1D q` yields `x2Slice u q`. -/
@[simp] theorem slicePairX2_exp1D (u : FormalSeries) (q : ℤ) :
    slicePairX2 u (exp1D q) = x2Slice u q := funext fun k₁ ↦ pair1D_exp1D (fun n ↦ u ![k₁, n]) q
/-- Compatibility between `x1Slice u p` and `x2Slice u q`: both pair to `u ![p, q]`. -/
theorem pair1D_x2Slice_eq_pair1D_x1Slice (u : FormalSeries) (p q : ℤ) :
    pair1D (x2Slice u q) (exp1D p) = pair1D (x1Slice u p) (exp1D q) := by
  simp only [pair1D_exp1D, x2Slice_apply, x1Slice_apply]

private theorem intervalIntegral_cexp_int_mul (n : ℤ) :
    (∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (n : ℂ) * x)) =
      if n = 0 then (2 * Real.pi : ℂ) else 0 := by
  by_cases hn : n = 0
  · subst hn; simp [Complex.real_smul]
  · have hc : Complex.I * (n : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 hn)
    have hint : (∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (n : ℂ) * x)) =
        ∫ x in (0 : ℝ)..(2 * Real.pi), Complex.exp ((Complex.I * (n : ℂ)) * x) :=
      intervalIntegral.integral_congr fun _ _ ↦ by ring_nf
    have hexp : Complex.exp ((Complex.I * (n : ℂ)) * ((2 * Real.pi : ℝ) : ℂ)) = 1 := by
      rw [show (Complex.I * (n : ℂ)) * ((2 * Real.pi : ℝ) : ℂ) =
        (n : ℂ) * (2 * ↑Real.pi * Complex.I) by push_cast; ring, Complex.exp_int_mul_two_pi_mul_I]
    rw [hint, _root_.integral_exp_mul_complex hc, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      hexp, sub_self, zero_div]
    exact (ite_eq_right fun h ↦ absurd h hn).symm

/-- Exact normalized integral representation of `x1Slice` on trigonometric polynomials over
`[0, 2π]`, showing `(2π)⁻¹ ∫₀^{2π} P(x₁, x₂) e^{-i p x₁} dx₁ = ∑ k₂, x1Slice u p k₂ e^{i k₂ x₂}`.
-/
theorem inv_two_pi_integral_trigPolyEval_mul_cexp (S : Finset (Fin 2 → ℤ)) (u : FormalSeries)
    (p : ℤ) (x₂ : ℝ) :
    (2 * Real.pi : ℂ)⁻¹ * ∫ x₁ in (0 : ℝ)..(2 * Real.pi), trigPolyEval S u x₁ x₂ *
        Complex.exp (-Complex.I * (p : ℂ) * x₁) =
      ∑ k₂ ∈ S.image (· 1), x1Slice (fun k ↦ if k ∈ S then u k else 0) p k₂ *
        Complex.exp (Complex.I * (k₂ : ℂ) * x₂) := by
  have hfun : (fun x₁ : ℝ ↦ trigPolyEval S u x₁ x₂ * Complex.exp (-Complex.I * (p : ℂ) * x₁)) =
      fun x₁ : ℝ ↦ ∑ k ∈ S, u k * Complex.exp (Complex.I * ((k 0 : ℂ) * (x₁ : ℂ) +
        (k 1 : ℂ) * (x₂ : ℂ))) * Complex.exp (-Complex.I * (p : ℂ) * (x₁ : ℂ)) :=
    funext fun _ ↦ by rw [trigPolyEval_def, Finset.sum_mul]
  have hterm (k : Fin 2 → ℤ) :
      (∫ x₁ in (0 : ℝ)..(2 * Real.pi), u k * Complex.exp (Complex.I * ((k 0 : ℂ) * (x₁ : ℂ) +
          (k 1 : ℂ) * (x₂ : ℂ))) * Complex.exp (-Complex.I * (p : ℂ) * (x₁ : ℂ))) =
        (u k * Complex.exp (Complex.I * (k 1 : ℂ) * x₂)) *
          if k 0 = p then (2 * Real.pi : ℂ) else 0 := by
    have heq : (fun x₁ : ℝ ↦ u k * Complex.exp (Complex.I * ((k 0 : ℂ) * (x₁ : ℂ) +
          (k 1 : ℂ) * (x₂ : ℂ))) * Complex.exp (-Complex.I * (p : ℂ) * (x₁ : ℂ))) =
        fun x₁ : ℝ ↦ (u k * Complex.exp (Complex.I * (k 1 : ℂ) * (x₂ : ℂ))) *
          Complex.exp (Complex.I * ((k 0 - p : ℤ) : ℂ) * (x₁ : ℂ)) := funext fun x₁ ↦ by
      rw [mul_assoc, ← Complex.exp_add, show Complex.I * ((k 0 : ℂ) * x₁ + (k 1 : ℂ) * x₂) +
        -Complex.I * (p : ℂ) * x₁ = Complex.I * (k 1 : ℂ) * x₂ +
        Complex.I * ((k 0 - p : ℤ) : ℂ) * x₁ by push_cast; ring, Complex.exp_add]; ring
    rw [heq, intervalIntegral.integral_const_mul, intervalIntegral_cexp_int_mul (k 0 - p)]
    simp only [sub_eq_zero]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [hfun, intervalIntegral.integral_finsetSum fun _ _ ↦
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)]
  simp_rw [hterm, Finset.mul_sum]
  have hleft : ∑ k ∈ S, (2 * Real.pi : ℂ)⁻¹ * (u k * Complex.exp (Complex.I * (k 1 : ℂ) * x₂) *
        if k 0 = p then (2 * Real.pi : ℂ) else 0) =
      ∑ k ∈ S with k 0 = p, u k * Complex.exp (Complex.I * (k 1 : ℂ) * x₂) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk0 : k 0 = p
    · simp only [hk0, ↓reduceIte]; field_simp [hpi]
    · simp [hk0]
  have hright : ∑ k₂ ∈ S.image (· 1), x1Slice (fun k ↦ if k ∈ S then u k else 0) p k₂ *
        Complex.exp (Complex.I * (k₂ : ℂ) * x₂) =
      ∑ k₂ ∈ (S.image (· 1)).filter (fun k₂ ↦ ![p, k₂] ∈ S),
        u ![p, k₂] * Complex.exp (Complex.I * (k₂ : ℂ) * x₂) := by
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [x1Slice_apply]; split_ifs <;> simp
  have him : Finset.image (fun k₂ : ℤ ↦ ![p, k₂])
      ((S.image (· 1)).filter (fun k₂ ↦ ![p, k₂] ∈ S)) = S.filter (fun k ↦ k 0 = p) := by
    ext k; simp only [Finset.mem_image, Finset.mem_filter]; constructor
    · rintro ⟨k₂, ⟨_, hk₂⟩, rfl⟩; exact ⟨hk₂, vec2_zero p k₂⟩
    · rintro ⟨hk, hk0⟩
      have hpk : ![p, k 1] = k := by ext i; fin_cases i <;> [exact hk0.symm; rfl]
      exact ⟨k 1, ⟨⟨k, hk, rfl⟩, hpk.symm ▸ hk⟩, hpk⟩
  rw [hleft, hright, ← him, Finset.sum_image (fun _ _ _ _ hab ↦ by simpa using congrFun hab 1)]
  exact Finset.sum_congr rfl fun k₂ _ ↦ by rw [vec2_one]

end ShiftsParityAndSlices

/-! ### 2. Periodic Mizohata Operator, Growth Weights, and Proposition 2 -/

section MizohataOperator

/-- Periodic Mizohata operator `∂_{x₁} u + i sin(x₁) ∂_{x₂} u` on formal Fourier series. -/
def mizohataOp (u : FormalSeries) : FormalSeries :=
  partialDeriv1 u + (1 / 2 : ℂ) •
    (shiftFourier ![1, 0] (partialDeriv2 u) - shiftFourier ![-1, 0] (partialDeriv2 u))
/-- Definitional unfolding of `mizohataOp`. -/
theorem mizohataOp_def (u : FormalSeries) :
    mizohataOp u = partialDeriv1 u + (1 / 2 : ℂ) •
      (shiftFourier ![1, 0] (partialDeriv2 u) - shiftFourier ![-1, 0] (partialDeriv2 u)) := by rfl

/-- Exact Fourier-mode evaluation of `mizohataOp`. -/
@[simp] theorem mizohataOp_apply (u : FormalSeries) (k : Fin 2 → ℤ) :
    mizohataOp u k = Complex.I *
      ((k 0 : ℂ) * u k + ((k 1 : ℂ) / 2) * (u ![k 0 - 1, k 1] - u ![k 0 + 1, k 1])) := by
  rw [mizohataOp_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, partialDeriv1_apply,
    shiftFourier_apply, shiftFourier_apply,
    show k - ![1, 0] = ![k 0 - 1, k 1] by ext i; fin_cases i <;> simp,
    show k - ![-1, 0] = ![k 0 + 1, k 1] by ext i; fin_cases i <;> simp [sub_neg_eq_add],
    partialDeriv2_apply, partialDeriv2_apply, vec2_one, vec2_one]; ring
/-- Evaluation of `mizohataOp` at `![a, b]`. -/
theorem mizohataOp_apply_mk (u : FormalSeries) (a b : ℤ) :
    mizohataOp u ![a, b] = Complex.I *
      ((a : ℂ) * u ![a, b] + ((b : ℂ) / 2) * (u ![a - 1, b] - u ![a + 1, b])) := by
  rw [mizohataOp_apply, vec2_zero, vec2_one]
/-- `mizohataOp 0 = 0`. -/
@[simp] theorem mizohataOp_zero : mizohataOp 0 = 0 :=
  funext fun k ↦ by simp only [mizohataOp_apply, Pi.zero_apply, mul_zero, sub_self, add_zero]
/-- Additivity of `mizohataOp`. -/
theorem mizohataOp_add (u v : FormalSeries) : mizohataOp (u + v) = mizohataOp u + mizohataOp v :=
  funext fun k ↦ by simp only [mizohataOp_apply, Pi.add_apply]; ring
/-- Subtraction compatibility of `mizohataOp`. -/
theorem mizohataOp_sub (u v : FormalSeries) : mizohataOp (u - v) = mizohataOp u - mizohataOp v :=
  funext fun k ↦ by simp only [mizohataOp_apply, Pi.sub_apply]; ring
/-- Homogeneity of `mizohataOp`. -/
theorem mizohataOp_smul (c : ℂ) (u : FormalSeries) : mizohataOp (c • u) = c • mizohataOp u :=
  funext fun k ↦ by simp only [mizohataOp_apply, Pi.smul_apply, smul_eq_mul]; ring
/-- `mizohataOp u 0 = 0` for every formal series `u`. -/
theorem mizohataOp_apply_zero (u : FormalSeries) : mizohataOp u 0 = 0 := by
  simp only [mizohataOp_apply, Pi.zero_apply, Int.cast_zero, zero_mul, zero_div, add_zero, mul_zero]
/-- On modes with `k₁ = 0`, `mizohataOp u ![a, 0] = i a u ![a, 0]`. -/
theorem mizohataOp_apply_right_zero (u : FormalSeries) (a : ℤ) :
    mizohataOp u ![a, 0] = Complex.I * (a : ℂ) * u ![a, 0] := by
  simp only [mizohataOp_apply_mk, Int.cast_zero, zero_div, zero_mul, add_zero, mul_assoc]

/-- Bridge connecting `mizohataOp` to `UnitAddTorus.partialDerivL` and `UnitAddTorus.mulCharSobolev`
on `UnitAddTorus.TorusSobolev 2 (2 * Real.pi) m`. -/
theorem mFourierCoeff_mizohata_toTorusSobolev (m : ℕ)
    (u : RealSobolev ((m + 1 : ℕ) : ℝ)) (k : Fin 2 → ℤ) :
    UnitAddTorus.mFourierCoeff
        (UnitAddTorus.partialDerivL 2 (2 * Real.pi) m 0 (toTorusSobolev (m + 1) u) +
          ((1 / 2 : ℂ) •
            (UnitAddTorus.mulCharSobolev 2 (2 * Real.pi) m ![1, 0]
                (UnitAddTorus.partialDerivL 2 (2 * Real.pi) m 1 (toTorusSobolev (m + 1) u)) -
              UnitAddTorus.mulCharSobolev 2 (2 * Real.pi) m ![-1, 0]
                (UnitAddTorus.partialDerivL 2 (2 * Real.pi) m 1
                  (toTorusSobolev (m + 1) u))))).val k = mizohataOp u.coeff k := by
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  rw [UnitAddTorus.TorusSobolev.val_add, UnitAddTorus.mFourierCoeff_add_periodic h2pi,
    mFourierCoeff_partialDerivL_zero_toTorusSobolev, UnitAddTorus.TorusSobolev.val_smul,
    UnitAddTorus.mFourierCoeff_smul_periodic h2pi, UnitAddTorus.TorusSobolev.val_sub,
    UnitAddTorus.mFourierCoeff_sub_periodic h2pi, UnitAddTorus.mFourierCoeff_mulCharSobolev,
    UnitAddTorus.mFourierCoeff_mulCharSobolev, mFourierCoeff_partialDerivL_one_toTorusSobolev,
    mFourierCoeff_partialDerivL_one_toTorusSobolev]; rfl

/-- `mizohataOp` maps `x₁`-odd series to `x₁`-even series. -/
theorem IsOddX1.mizohataOp_isEvenX1 {u : FormalSeries} (hu : IsOddX1 u) :
    IsEvenX1 (mizohataOp u) := by
  rw [isEvenX1_iff_coords]; intro a b; have hu' := (isOddX1_iff_coords u).1 hu
  rw [mizohataOp_apply_mk, mizohataOp_apply_mk, hu' a b,
    show u ![-a - 1, b] = -u ![a + 1, b] by rw [show -a - 1 = -(a + 1) by ring]; exact hu' _ b,
    show u ![-a + 1, b] = -u ![a - 1, b] by rw [show -a + 1 = -(a - 1) by ring]; exact hu' _ b]
  push_cast; ring
/-- `mizohataOp` maps `x₁`-even series to `x₁`-odd series. -/
theorem IsEvenX1.mizohataOp_isOddX1 {u : FormalSeries} (hu : IsEvenX1 u) :
    IsOddX1 (mizohataOp u) := by
  rw [isOddX1_iff_coords]; intro a b; have hu' := (isEvenX1_iff_coords u).1 hu
  rw [mizohataOp_apply_mk, mizohataOp_apply_mk, hu' a b,
    show u ![-a - 1, b] = u ![a + 1, b] by rw [show -a - 1 = -(a + 1) by ring]; exact hu' _ b,
    show u ![-a + 1, b] = u ![a - 1, b] by rw [show -a + 1 = -(a - 1) by ring]; exact hu' _ b]
  push_cast; ring
/-- Recurrence equivalence for `mizohataOp u ![a, b] = f ![a, b]` when `b ≠ 0`. -/
theorem mizohataOp_apply_eq_iff_recurrence (u f : FormalSeries) (a b : ℤ) (hb : b ≠ 0) :
    mizohataOp u ![a, b] = f ![a, b] ↔ u ![a + 1, b] =
      (2 / (b : ℂ)) * ((a : ℂ) * u ![a, b] + Complex.I * f ![a, b]) + u ![a - 1, b] := by
  have hbc : (b : ℂ) ≠ 0 := Int.cast_ne_zero.2 hb
  rw [mizohataOp_apply_mk]; refine ⟨fun h ↦ ?_, fun h ↦ by
    rw [h]; field_simp [hbc]; ring_nf; rw [Complex.I_sq]; ring⟩
  have hmul : (a : ℂ) * u ![a, b] + ((b : ℂ) / 2) * (u ![a - 1, b] - u ![a + 1, b]) =
      -Complex.I * f ![a, b] := by rw [← h, ← mul_assoc]; simp [Complex.I_mul_I]
  have hlin : (b : ℂ) * u ![a + 1, b] =
      2 * ((a : ℂ) * u ![a, b] + Complex.I * f ![a, b]) + (b : ℂ) * u ![a - 1, b] := by
    linear_combination -2 * hmul
  rw [← mul_div_cancel_left₀ (u ![a + 1, b]) hbc, hlin]; field_simp [hbc]

/-- Exponential-factorial dual space: `‖u k‖ ≤ C * r ^ |k₀| * |k₀|!` for all `k`. -/
def MemExpFactorialDual (r : ℝ) (u : FormalSeries) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin 2 → ℤ,
    ‖u k‖ ≤ C * r ^ (k 0).natAbs * ((k 0).natAbs.factorial : ℝ)
/-- Definitional unfolding of `MemExpFactorialDual`. -/
theorem memExpFactorialDual_def (r : ℝ) (u : FormalSeries) :
    MemExpFactorialDual r u ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin 2 → ℤ,
      ‖u k‖ ≤ C * r ^ (k 0).natAbs * ((k 0).natAbs.factorial : ℝ) := by rfl
/-- At `r = 1`, `MemExpFactorialDual 1 u` coincides with `MemFactorialDual u`. -/
theorem memExpFactorialDual_one_iff (u : FormalSeries) :
    MemExpFactorialDual 1 u ↔ MemFactorialDual u := by
  simp only [memExpFactorialDual_def, memFactorialDual_def, one_pow, mul_one]
/-- Monotonicity of `MemExpFactorialDual` in `r` when `0 ≤ r₁ ≤ r₂`. -/
theorem MemExpFactorialDual.mono {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr : r₁ ≤ r₂) {u : FormalSeries}
    (hu : MemExpFactorialDual r₁ u) : MemExpFactorialDual r₂ u := by
  rcases hu with ⟨C, hC0, hC⟩
  exact ⟨C, hC0, fun k ↦ (hC k).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr₁ hr _) hC0) (Nat.cast_nonneg _))⟩

private def mizohataRay (u₀ u₁ c : ℂ) (g : ℕ → ℂ) : ℕ → ℂ
  | 0 => u₀ | 1 => u₁
  | n + 2 => c * (((n + 1 : ℕ) : ℂ) * mizohataRay u₀ u₁ c g (n + 1) + g (n + 1)) +
      mizohataRay u₀ u₁ c g n
private theorem mizohataRay_zero (u₀ u₁ c : ℂ) (g : ℕ → ℂ) : mizohataRay u₀ u₁ c g 0 = u₀ := rfl
private theorem mizohataRay_one (u₀ u₁ c : ℂ) (g : ℕ → ℂ) : mizohataRay u₀ u₁ c g 1 = u₁ := rfl
private theorem mizohataRay_succ_succ (u₀ u₁ c : ℂ) (g : ℕ → ℂ) (n : ℕ) :
    mizohataRay u₀ u₁ c g (n + 2) = c * (((n + 1 : ℕ) : ℂ) *
      mizohataRay u₀ u₁ c g (n + 1) + g (n + 1)) + mizohataRay u₀ u₁ c g n := rfl
private theorem eq_mizohataRay_of_rec {r : ℕ → ℂ} {u₀ u₁ c : ℂ} {g : ℕ → ℂ}
    (h0 : r 0 = u₀) (h1 : r 1 = u₁)
    (hrec : ∀ n : ℕ, r (n + 2) = c * (((n + 1 : ℕ) : ℂ) * r (n + 1) + g (n + 1)) + r n) :
    ∀ n : ℕ, r n = mizohataRay u₀ u₁ c g n := fun n ↦
  Nat.strong_induction_on n fun n ih ↦ match n with
    | 0 => h0 | 1 => h1
    | n + 2 => by rw [hrec n, mizohataRay_succ_succ, ih n (by omega), ih (n + 1) (by omega)]
private theorem norm_mizohataRay_le {u₀ u₁ c : ℂ} {g : ℕ → ℂ} {B : ℝ} {w : ℕ → ℝ}
    (hB : 0 ≤ B) (hc : ‖c‖ ≤ 2) (hw_mono : Monotone w) (hw_one : ∀ n, 1 ≤ w n)
    (h0 : ‖u₀‖ ≤ B * w 0) (h1 : ‖u₁‖ ≤ 2 * B * w 1) (hg : ∀ n, ‖g n‖ ≤ B * w n) :
    ∀ n : ℕ, ‖mizohataRay u₀ u₁ c g n‖ ≤ B * (2 : ℝ) ^ n * (n.factorial : ℝ) * w n := fun n ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | _ | n
      · simpa [mizohataRay_zero] using h0
      · simpa [mizohataRay_one, mul_comm 2 B, mul_assoc] using h1
      · rw [mizohataRay_succ_succ]
        have ihn := (ih n (by omega)).trans
          (mul_le_mul_of_nonneg_left (hw_mono (by omega : n ≤ n + 2)) (by positivity))
        have ihn1 := (ih (n + 1) (by omega)).trans
          (mul_le_mul_of_nonneg_left (hw_mono (by omega : n + 1 ≤ n + 2)) (by positivity))
        have hg1 := (hg (n + 1)).trans
          (mul_le_mul_of_nonneg_left (hw_mono (by omega : n + 1 ≤ n + 2)) hB)
        have htri : ‖c * (((n + 1 : ℕ) : ℂ) * mizohataRay u₀ u₁ c g (n + 1) + g (n + 1)) +
              mizohataRay u₀ u₁ c g n‖ ≤
            2 * ((n + 1 : ℝ) * ‖mizohataRay u₀ u₁ c g (n + 1)‖ + ‖g (n + 1)‖) +
              ‖mizohataRay u₀ u₁ c g n‖ := by
          refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl); rw [norm_mul]
          refine mul_le_mul hc ((norm_add_le _ _).trans ?_) (norm_nonneg _) (by norm_num)
          rw [norm_mul, Complex.norm_natCast, Nat.cast_add, Nat.cast_one]
        have h2pow : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) * ((n + 1).factorial : ℝ) := by
          have : (2 : ℝ) ≤ (2 : ℝ) ^ (n + 1) :=
            (pow_one 2).symm.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
          have : (1 : ℝ) ≤ ((n + 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (n + 1)
          nlinarith
        have hfac : (2 : ℝ) ^ n * (n.factorial : ℝ) ≤
            (2 : ℝ) ^ (n + 1) * ((n + 1).factorial : ℝ) :=
          mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
            (by exact_mod_cast Nat.factorial_le (by omega)) (by positivity) (by positivity)
        have hm1 := mul_le_mul_of_nonneg_left ihn1 (by positivity : (0 : ℝ) ≤ n + 1)
        have hstep : 2 * ((n + 1 : ℝ) * (2 : ℝ) ^ (n + 1) * ((n + 1).factorial : ℝ) + 1) +
            (2 : ℝ) ^ n * (n.factorial : ℝ) ≤ (2 : ℝ) ^ (n + 2) * ((n + 2).factorial : ℝ) := by
          have : ((n + 2).factorial : ℝ) = ((n + 1 : ℝ) + 1) * ((n + 1).factorial : ℝ) := by
            rw [Nat.factorial_succ]; push_cast; ring
          rw [this, pow_succ (2 : ℝ) (n + 1)]; nlinarith
        calc ‖c * (((n + 1 : ℕ) : ℂ) * mizohataRay u₀ u₁ c g (n + 1) + g (n + 1)) +
              mizohataRay u₀ u₁ c g n‖
            ≤ B * w (n + 2) * (2 * ((n + 1 : ℝ) * (2 : ℝ) ^ (n + 1) *
                ((n + 1).factorial : ℝ) + 1) + (2 : ℝ) ^ n * (n.factorial : ℝ)) := by linarith
          _ ≤ B * (2 : ℝ) ^ (n + 2) * ((n + 2).factorial : ℝ) * w (n + 2) :=
              (mul_le_mul_of_nonneg_left hstep (mul_nonneg hB (zero_le_one.trans
                (hw_one (n + 2))))).trans_eq (by ring)
private def growthLowerSeq : ℕ → ℝ
  | 0 => 0 | 1 => 1
  | n + 2 => 2 * ((n + 1 : ℕ) : ℝ) * growthLowerSeq (n + 1) + growthLowerSeq n
private theorem growthLowerSeq_nonneg : ∀ n : ℕ, 0 ≤ growthLowerSeq n := fun n ↦
  Nat.strong_induction_on n fun n ih ↦ match n with
    | 0 => le_rfl | 1 => zero_le_one
    | n + 2 => by rw [growthLowerSeq]; have := ih n (by omega); have := ih (n + 1) (by omega)
                  positivity
private theorem growthLowerSeq_ge : ∀ n : ℕ, 1 ≤ n →
    (2 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) ≤ growthLowerSeq n := fun n hn ↦ by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases n with _ | _ | n
      · omega
      · simp [growthLowerSeq]
      · rw [growthLowerSeq]; have ihn1 := ih (n + 1) (by omega) (by omega)
        have hn0 := growthLowerSeq_nonneg n
        have hfac : (((n + 1).factorial : ℕ) : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
          rw [Nat.factorial_succ]; push_cast; ring
        simp only [Nat.add_sub_cancel] at ihn1 ⊢
        rw [hfac, pow_succ]; nlinarith [mul_le_mul_of_nonneg_left ihn1
          (by positivity : (0 : ℝ) ≤ 2 * ((n + 1 : ℕ) : ℝ))]
private theorem not_memFactorialDual_of_lower (u : FormalSeries) (hlow : ∀ n : ℕ, 1 ≤ n →
    (2 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) ≤ ‖u ![n, 1]‖) : ¬ MemFactorialDual u := by
  intro hmem; rcases (memFactorialDual_def u).1 hmem with ⟨C, _, hC⟩
  have hpow_ge : ∀ k : ℕ, 3 ≤ k → 2 * k + 1 ≤ 2 ^ k := fun k hk ↦ by
    induction k, hk using Nat.le_induction with
    | base => norm_num
    | succ m hm ih =>
        have : 2 ≤ 2 ^ m := (pow_one 2).symm.trans_le (pow_le_pow_right₀ (by norm_num) (by omega))
        rw [pow_succ']; omega
  let N : ℕ := Nat.ceil (max C 3) + 1; let m : ℕ := 2 * N
  have h3 : 3 ≤ Nat.ceil (max C 3) := by exact_mod_cast (le_max_right C 3).trans (Nat.le_ceil _)
  have hN3 : 3 ≤ N := by omega
  have hCN : C < (N : ℝ) := lt_of_le_of_lt ((le_max_left C 3).trans (Nat.le_ceil _))
    (by dsimp only [N]; push_cast; linarith)
  have hm_ge := hlow (m + 1) (by omega); have hm_up := hC ![((m + 1 : ℕ) : ℤ), 1]
  rw [vec2_zero] at hm_up; simp only [Int.natAbs_natCast, Nat.add_sub_cancel] at hm_ge hm_up
  have hcancel : (2 : ℝ) ^ m ≤ C * ((m + 1 : ℕ) : ℝ) := le_of_mul_le_mul_right
    (hm_ge.trans (hm_up.trans_eq (by rw [Nat.factorial_succ]; push_cast; ring))) (by positivity)
  have hlt : C * ((m + 1 : ℕ) : ℝ) < (2 : ℝ) ^ m := by
    have hm1 : ((m + 1 : ℕ) : ℝ) = 2 * (N : ℝ) + 1 := by dsimp only [m]; push_cast; ring
    have hmpow : (2 : ℝ) ^ m = (2 : ℝ) ^ N * (2 : ℝ) ^ N := by dsimp only [m]; rw [two_mul, pow_add]
    rw [hm1, hmpow]
    rcases le_total C 0 with hC0 | hC0
    · exact (mul_nonpos_of_nonpos_of_nonneg hC0 (by positivity)).trans_lt (by positivity)
    · exact (mul_le_mul_of_nonneg_left (by exact_mod_cast hpow_ge N hN3) hC0).trans_lt
        (mul_lt_mul_of_pos_right (hCN.trans (by exact_mod_cast Nat.lt_two_pow_self (n := N)))
          (by positivity))
  linarith
private def mizohataOddRay (f : FormalSeries) (b : ℤ) : ℕ → ℂ :=
  mizohataRay 0 (Complex.I * f ![0, b] / (b : ℂ)) (2 / (b : ℂ)) (fun n ↦ Complex.I * f ![n, b])
private def mizohataOddSol (f : FormalSeries) (k : Fin 2 → ℤ) : ℂ :=
  if k 1 = 0 then (if k 0 = 0 then 0 else f k / (Complex.I * (k 0 : ℂ)))
  else if 0 ≤ k 0 then mizohataOddRay f (k 1) (k 0).natAbs
  else -mizohataOddRay f (k 1) (k 0).natAbs
private theorem mizohataOddSol_isOddX1 {f : FormalSeries} (hf : IsEvenX1 f) :
    IsOddX1 (mizohataOddSol f) := by
  rw [isOddX1_iff_coords]; intro a b; by_cases hb : b = 0
  · subst hb; by_cases ha : a = 0
    · subst ha; simp [mizohataOddSol]
    · simp only [mizohataOddSol, vec2_one, vec2_zero, ↓reduceIte, neg_eq_zero, ha, Int.cast_neg,
        (isEvenX1_iff_coords f).1 hf a 0]; ring
  · by_cases ha : a = 0
    · subst ha; simp [mizohataOddSol, hb, mizohataOddRay, mizohataRay_zero]
    · rcases lt_or_gt_of_ne (Ne.symm ha) with _ | _
      · simp only [mizohataOddSol, hb, ↓reduceIte, vec2_zero, vec2_one, show ¬ 0 ≤ -a by omega,
          show 0 ≤ a by omega, Int.natAbs_neg]
      · simp only [mizohataOddSol, hb, ↓reduceIte, vec2_zero, vec2_one, show 0 ≤ -a by omega,
          show ¬ 0 ≤ a by omega, Int.natAbs_neg, neg_neg]
private theorem mizohataOddSol_mk_nat {f : FormalSeries} {b : ℤ} (hb : b ≠ 0) (n : ℕ) :
    mizohataOddSol f ![((n : ℕ) : ℤ), b] = mizohataOddRay f b n := by
  simp only [mizohataOddSol, vec2_one, vec2_zero, hb, ↓reduceIte, Int.natCast_nonneg,
    Int.natAbs_natCast]

private theorem mizohataOp_mizohataOddSol {f : FormalSeries} (hf : IsEvenX1 f) (hf0 : f 0 = 0) :
    mizohataOp (mizohataOddSol f) = f := by
  have hodd := mizohataOddSol_isOddX1 hf; have heven_op := hodd.mizohataOp_isEvenX1
  ext k; rw [show k = ![k 0, k 1] by ext i; fin_cases i <;> rfl]
  have hnonneg : ∀ (n : ℕ) (b : ℤ), mizohataOp (mizohataOddSol f) ![((n : ℕ) : ℤ), b] =
      f ![((n : ℕ) : ℤ), b] := fun n b ↦ by
    by_cases hb : b = 0
    · subst hb; rcases n with _ | n
      · rw [Nat.cast_zero, show (![0, 0] : Fin 2 → ℤ) = 0 by ext i; fin_cases i <;> rfl,
          mizohataOp_apply_zero, hf0]
      · have hne : (((n + 1 : ℕ) : ℤ)) ≠ 0 := by omega
        rw [mizohataOp_apply_right_zero]; simp only [mizohataOddSol, vec2_one, vec2_zero,
          ↓reduceIte, hne]
        exact mul_div_cancel₀ _ (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 hne))
    · rw [mizohataOp_apply_eq_iff_recurrence _ _ _ _ hb]; rcases n with _ | n
      · have h1 : mizohataOddSol f ![1, b] = Complex.I * f ![0, b] / (b : ℂ) := by
          simpa [mizohataOddRay, mizohataRay_one] using mizohataOddSol_mk_nat (f := f) hb 1
        have hbc : (b : ℂ) ≠ 0 := Int.cast_ne_zero.2 hb
        rw [Nat.cast_zero, zero_add, zero_sub, Int.cast_zero, zero_mul, zero_add,
          (isOddX1_iff_coords _).1 hodd 1 b, h1]; field_simp [hbc]; ring
      · have hrec := mizohataRay_succ_succ 0 (Complex.I * f ![0, b] / (b : ℂ)) (2 / (b : ℂ))
          (fun m ↦ Complex.I * f ![m, b]) n
        change mizohataOddRay f b (n + 2) = (2 / (b : ℂ)) * (((n + 1 : ℕ) : ℂ) *
          mizohataOddRay f b (n + 1) + Complex.I * f ![((n + 1 : ℕ) : ℤ), b]) +
          mizohataOddRay f b n at hrec
        rw [show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) by omega,
          show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, mizohataOddSol_mk_nat hb (n + 2),
          mizohataOddSol_mk_nat hb (n + 1), mizohataOddSol_mk_nat hb n]; exact hrec
  by_cases h0 : 0 ≤ k 0
  · rw [show k 0 = ((k 0).toNat : ℤ) from (Int.toNat_of_nonneg h0).symm]; exact hnonneg _ _
  · rw [← (isEvenX1_iff_coords _).1 heven_op (k 0) (k 1),
      ← (isEvenX1_iff_coords f).1 hf (k 0) (k 1),
      show -k 0 = ((-k 0).toNat : ℤ) from (Int.toNat_of_nonneg (by omega)).symm]; exact hnonneg _ _

private theorem eq_mizohataOddSol_of_isOddX1 {u f : FormalSeries}
    (hu : IsOddX1 u) (heq : mizohataOp u = f) : u = mizohataOddSol f := by
  ext k; rw [show k = ![k 0, k 1] by ext i; fin_cases i <;> rfl]
  by_cases hb : k 1 = 0
  · rw [hb]; by_cases ha : k 0 = 0
    · rw [ha, hu.apply_zero_left 0]; simp [mizohataOddSol]
    · have hfk := congrFun heq ![k 0, 0]; rw [mizohataOp_apply_right_zero] at hfk
      have hsol : u ![k 0, 0] = f ![k 0, 0] / (Complex.I * (k 0 : ℂ)) := eq_div_of_mul_eq
        (mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 ha)) (by simpa [mul_comm] using hfk)
      simp [mizohataOddSol, ha, hsol]
  · have hnat : ∀ n : ℕ, u ![((n : ℕ) : ℤ), k 1] = mizohataOddRay f (k 1) n := by
      refine eq_mizohataRay_of_rec (hu.apply_zero_left (k 1)) ?_ fun n ↦ ?_
      · have hfk0 := (mizohataOp_apply_eq_iff_recurrence u f 0 (k 1) hb).1 (congrFun heq ![0, k 1])
        rw [Int.cast_zero, zero_add, zero_sub, zero_mul, zero_add,
          (isOddX1_iff_coords u).1 hu 1 (k 1)] at hfk0
        have hbc : ((k 1 : ℤ) : ℂ) ≠ 0 := Int.cast_ne_zero.2 hb
        have h2 : (2 : ℂ) * u ![1, k 1] = (2 / ((k 1 : ℤ) : ℂ)) * (Complex.I * f ![0, k 1]) := by
          linear_combination hfk0
        calc u ![1, k 1] = ((2 : ℂ) * u ![1, k 1]) / 2 := by ring
          _ = ((2 / ((k 1 : ℤ) : ℂ)) * (Complex.I * f ![0, k 1])) / 2 := by rw [h2]
          _ = Complex.I * f ![0, k 1] / ((k 1 : ℤ) : ℂ) := by field_simp [hbc]
      · simpa [Nat.cast_add, add_assoc] using (mizohataOp_apply_eq_iff_recurrence u f (n + 1)
          (k 1) hb).1 (congrFun heq ![((n + 1 : ℕ) : ℤ), k 1])
    by_cases ha : 0 ≤ k 0
    · rw [show k 0 = ((k 0).natAbs : ℤ) from (Int.natAbs_of_nonneg ha).symm, hnat _]
      simp only [mizohataOddSol, vec2_one, vec2_zero, hb, ↓reduceIte, Int.natCast_nonneg,
        Int.natAbs_natCast]
    · rw [show k 0 = -((k 0).natAbs : ℤ) from by omega,
        (isOddX1_iff_coords u).1 hu (k 0).natAbs (k 1), hnat _]
      simp only [mizohataOddSol, vec2_one, vec2_zero, hb, ↓reduceIte,
        show ¬ 0 ≤ -((k 0).natAbs : ℤ) by omega, Int.natAbs_neg, Int.natAbs_natCast]

/-- Formal existence and uniqueness for the inhomogeneous periodic Mizohata equation. -/
theorem prop2_existsUnique_formal {f : FormalSeries} (heven : IsEvenX1 f) (hf0 : f 0 = 0) :
    ∃! u : FormalSeries, IsOddX1 u ∧ mizohataOp u = f :=
  ⟨mizohataOddSol f, ⟨mizohataOddSol_isOddX1 heven, mizohataOp_mizohataOddSol heven hf0⟩,
    fun _ ⟨hu_odd, hu_eq⟩ ↦ eq_mizohataOddSol_of_isOddX1 hu_odd hu_eq⟩

/-- Counterexample showing `f 0 = 0` cannot be omitted in the periodic Mizohata equation. -/
theorem prop2_counterexample_mean_obstruction :
    let f : FormalSeries := (RealSobolev.monomial 0 0).coeff
    MemHInfty f ∧ IsEvenX1 f ∧ ¬ ∃ u : FormalSeries, mizohataOp u = f := by
  dsimp only; refine ⟨(memHInfty_iff_forall_bound _).2 fun _ ↦ ⟨1, fun k ↦ by
      by_cases hk : k = 0 <;> simp [RealSobolev.coeff_monomial, hk]⟩, fun k ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · have hk : reflectX1 k = 0 ↔ k = 0 :=
      ⟨fun h ↦ by simpa using congrArg reflectX1 h, fun h ↦ by subst h; simp⟩
    by_cases h0 : k = 0 <;> simp [RealSobolev.coeff_monomial, h0, hk]
  · have h0 := congrFun hu 0
    rw [mizohataOp_apply_zero, RealSobolev.coeff_monomial, Pi.single_eq_same] at h0
    exact zero_ne_one h0

/-- Counterexample refuting $l_1^*(|k_1|!)$ membership for `mizohataOp u = e^{i x₂}`. -/
theorem prop2_counterexample_not_memFactorialDual :
    let f : FormalSeries := fun k ↦ if k = ![0, 1] then 1 else 0
    MemHInfty f ∧ IsEvenX1 f ∧ f 0 = 0 ∧
      (∃! u : FormalSeries, IsOddX1 u ∧ mizohataOp u = f) ∧
      ∀ u : FormalSeries, IsOddX1 u → mizohataOp u = f →
        (∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) ≤ ‖u ![n, 1]‖) ∧
          ¬ MemFactorialDual u := by
  let f : FormalSeries := fun k ↦ if k = ![0, 1] then 1 else 0
  have hf_inf : MemHInfty f := (memHInfty_iff_forall_bound f).2 fun l ↦
    ⟨oneAddFreqSq ![0, 1] ^ l, fun k ↦ by
      by_cases hk : k = ![0, 1]
      · subst hk; simp [f]
      · simp [f, hk, pow_nonneg (oneAddFreqSq_pos _).le l]⟩
  have hf_even : IsEvenX1 f := (isEvenX1_iff_coords f).2 fun a b ↦ by
    have heq : (![-a, b] = (![0, 1] : Fin 2 → ℤ)) ↔ (![a, b] = (![0, 1] : Fin 2 → ℤ)) := by
      constructor <;> intro h <;> ext i <;> fin_cases i
      · exact neg_eq_zero.1 (by simpa using congrFun h 0)
      · exact congrFun h 1
      · exact show -a = 0 by have h0 := congrFun h 0; dsimp at h0; omega
      · exact congrFun h 1
    by_cases h : ![a, b] = (![0, 1] : Fin 2 → ℤ) <;> simp [f, h, heq]
  have hf0 : f 0 = 0 := ite_eq_right fun h ↦ by simpa using congrFun h 1
  refine ⟨hf_inf, hf_even, hf0, prop2_existsUnique_formal hf_even hf0, fun u hu_odd hu_eq ↦ ?_⟩
  have hsol := eq_mizohataOddSol_of_isOddX1 hu_odd hu_eq
  have hray : ∀ n : ℕ, u ![((n : ℕ) : ℤ), 1] = (growthLowerSeq n : ℂ) * Complex.I := fun n ↦ by
    rw [hsol, mizohataOddSol_mk_nat (by norm_num)]
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        rcases n with _ | _ | n
        · simp [mizohataOddRay, mizohataRay_zero, growthLowerSeq]
        · simp [mizohataOddRay, mizohataRay_one, growthLowerSeq]
        · have hne : ![((n + 1 : ℕ) : ℤ), 1] ≠ (![0, 1] : Fin 2 → ℤ) := fun h ↦ by
            have h0 := congrFun h 0; dsimp at h0; omega
          have hf_zero : f ![((n + 1 : ℕ) : ℤ), 1] = 0 := by
            dsimp only [f]; exact ite_eq_right (fun h ↦ absurd h hne)
          rw [mizohataOddRay, mizohataRay_succ_succ]
          change (2 / ((1 : ℤ) : ℂ)) * (((n + 1 : ℕ) : ℂ) * mizohataOddRay f 1 (n + 1) +
              Complex.I * f ![((n + 1 : ℕ) : ℤ), 1]) + mizohataOddRay f 1 n =
            (growthLowerSeq (n + 2) : ℂ) * Complex.I
          rw [ih n (by omega), ih (n + 1) (by omega), hf_zero, growthLowerSeq]; push_cast; ring
  have hlow : ∀ n : ℕ, 1 ≤ n →
      (2 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) ≤ ‖u ![((n : ℕ) : ℤ), 1]‖ := fun n hn ↦ by
    rw [hray n, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (growthLowerSeq_nonneg n)]; exact growthLowerSeq_ge n hn
  exact ⟨hlow, not_memFactorialDual_of_lower u hlow⟩

/-- Counterexample showing $k_2$-unbounded growth of `u` for a distribution `f ∈ H^{-3}`. -/
theorem prop2_counterexample_hNegInfty_unbounded_x2 :
    let f : FormalSeries := fun k ↦ if k 0 = 0 ∧ k 1 ≠ 0 then ((k 1 : ℂ) ^ 2) else 0
    MemRealSobolev (-3) f ∧ MemHNegInfty f ∧ IsEvenX1 f ∧ f 0 = 0 ∧
      ∀ u : FormalSeries, IsOddX1 u → mizohataOp u = f →
        (∀ b : ℤ, b ≠ 0 → ‖u ![1, b]‖ = |(b : ℝ)|) ∧
          ¬ ∃ R : ℕ → ℝ, ∀ k : Fin 2 → ℤ, ‖u k‖ ≤ R (k 0).natAbs := by
  let f : FormalSeries := fun k ↦ if k 0 = 0 ∧ k 1 ≠ 0 then ((k 1 : ℂ) ^ 2) else 0
  have hsum_int : Summable fun b : ℤ ↦ (1 + (b : ℝ) ^ 2)⁻¹ := by
    refine Summable.of_norm_bounded_eventually (Real.summable_one_div_int_pow.2
      (by norm_num : 1 < 2)) ?_
    filter_upwards [(Set.finite_singleton (0 : ℤ)).compl_mem_cofinite] with b hb
    rw [Real.norm_of_nonneg (by positivity), one_div]
    exact inv_anti₀ (sq_pos_of_ne_zero (Int.cast_ne_zero.2 hb)) (by linarith)
  have hf_sob : MemRealSobolev (-3) f := by
    rw [memRealSobolev_iff]; let ι : ℤ → Fin 2 → ℤ := fun b ↦ ![0, b]
    have hι : Function.Injective ι := fun a b h ↦ by simpa [ι] using congrFun h 1
    have hzero : ∀ k, k ∉ Set.range ι → oneAddFreqSq k ^ (-3 : ℝ) * ‖f k‖ ^ 2 = 0 := fun k hk ↦ by
      have hk0 : k 0 ≠ 0 := fun h0 ↦ hk ⟨k 1, by ext i; fin_cases i <;> [exact h0.symm; rfl]⟩
      simp [f, hk0]
    rw [← Function.Injective.summable_iff hι hzero]
    refine Summable.of_nonneg_of_le (fun b ↦ by
        dsimp only [Function.comp_apply]; have := oneAddFreqSq_rpow_pos (-3) (ι b); positivity)
      (fun b ↦ ?_) hsum_int
    dsimp only [Function.comp_apply]; by_cases hb : b = 0
    · subst hb; simp [f, ι]
    · have hbase : oneAddFreqSq (ι b) = 1 + (b : ℝ) ^ 2 := by simp [ι, oneAddFreqSq_def, freqSq_def]
      have hpos : 0 < 1 + (b : ℝ) ^ 2 := by positivity
      have hnorm : ‖f (ι b)‖ ^ 2 ≤ (1 + (b : ℝ) ^ 2) ^ 2 := by
        simp only [f, ι, vec2_zero, vec2_one, hb, ne_eq, not_false_eq_true, and_self, ↓reduceIte,
          norm_pow, Complex.norm_intCast, sq_abs]
        exact pow_le_pow_left₀ (sq_nonneg _) (by linarith) 2
      have hpow : (1 + (b : ℝ) ^ 2) ^ (-3 : ℝ) * (1 + (b : ℝ) ^ 2) ^ 2 = (1 + (b : ℝ) ^ 2)⁻¹ := by
        rw [← Real.rpow_natCast (1 + (b : ℝ) ^ 2) 2, ← Real.rpow_add hpos]
        norm_num [Real.rpow_neg hpos.le]
      rw [hbase]; exact (mul_le_mul_of_nonneg_left hnorm
        (Real.rpow_pos_of_pos hpos _).le).trans_eq hpow
  refine ⟨hf_sob, (memHNegInfty_def f).2 ⟨-3, hf_sob⟩, fun k ↦ by
      simp [reflectX1_zero, reflectX1_one], by simp, fun u hu_odd hu_eq ↦ ?_⟩
  have hnorm1 : ∀ b : ℤ, b ≠ 0 → ‖u ![1, b]‖ = |(b : ℝ)| := fun b hb ↦ by
    have hsol := congrFun (eq_mizohataOddSol_of_isOddX1 hu_odd hu_eq) ![1, b]
    have hbc : (b : ℂ) ≠ 0 := Int.cast_ne_zero.2 hb
    have h1 : u ![1, b] = Complex.I * (b : ℂ) := by
      rw [hsol]; simp only [mizohataOddSol, vec2_one, vec2_zero, hb, ↓reduceIte, zero_le_one,
        Int.natAbs_one, mizohataOddRay, mizohataRay_one, ne_eq, not_false_eq_true, and_self]
      field_simp [hbc]
    rw [h1, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
  refine ⟨hnorm1, fun ⟨R, hR⟩ ↦ ?_⟩; let b : ℤ := (Nat.ceil (max (R 1) 0) + 1 : ℕ)
  have hle := hR ![1, b]
  rw [hnorm1 b (by dsimp only [b]; omega), vec2_zero, Int.natAbs_one,
    abs_of_pos (by dsimp only [b]; positivity)] at hle
  have h1 : R 1 ≤ (Nat.ceil (max (R 1) 0) : ℝ) := (le_max_left (R 1) 0).trans (Nat.le_ceil _)
  dsimp only [b] at hle; push_cast at hle; linarith

/-- Sharp Sobolev estimate for the inhomogeneous periodic Mizohata equation: the unique `x₁`-odd
solution satisfies `‖u k‖ ≤ C * 2^{|k₀|} |k₀|! * (1 + k₀² + k₁²)^{\max(0, -m/2)}`. -/
theorem prop2_repaired_sobolev {m : ℝ} {f : FormalSeries}
    (hf : MemRealSobolev m f) (heven : IsEvenX1 f) (hf0 : f 0 = 0) :
    (∃! u : FormalSeries, IsOddX1 u ∧ mizohataOp u = f) ∧
      ∀ u : FormalSeries, IsOddX1 u → mizohataOp u = f →
        ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin 2 → ℤ,
          ‖u k‖ ≤ C * (2 : ℝ) ^ (k 0).natAbs * ((k 0).natAbs.factorial : ℝ) *
            oneAddFreqSq k ^ max 0 (-m / 2) := by
  refine ⟨prop2_existsUnique_formal heven hf0, fun u hu_odd hu_eq ↦ ?_⟩
  let fSob : RealSobolev m := ⟨f, hf⟩; let B : ℝ := ‖fSob‖; have hB : 0 ≤ B := norm_nonneg _
  let s : ℝ := max 0 (-m / 2); have hs0 : 0 ≤ s := le_max_left 0 (-m / 2)
  have hf_bound : ∀ k : Fin 2 → ℤ, ‖f k‖ ≤ B * oneAddFreqSq k ^ s := fun k ↦ by
    have hc := (RealSobolev.coeffCLM m k).le_opNorm fSob; rw [RealSobolev.coeffCLM_apply] at hc
    have hnorm := hc.trans (mul_le_mul_of_nonneg_right (RealSobolev.norm_coeffCLM_le m k) hB)
    have hexp : oneAddFreqSq k ^ (-(m / 2)) ≤ oneAddFreqSq k ^ s :=
      Real.rpow_le_rpow_of_exponent_le (one_le_oneAddFreqSq k)
        (by rw [← neg_div]; exact le_max_right 0 (-m / 2))
    exact hnorm.trans (by rw [mul_comm]; exact mul_le_mul_of_nonneg_left hexp hB)
  refine ⟨B, hB, fun k ↦ ?_⟩; have hsol := congrFun (eq_mizohataOddSol_of_isOddX1 hu_odd hu_eq) k
  have hsq : ((k 0).natAbs : ℝ) ^ 2 = (k 0 : ℝ) ^ 2 := by
    rw [← Int.cast_natCast, ← Int.cast_pow, Int.natAbs_sq, Int.cast_pow]
  have hfreq_abs : oneAddFreqSq ![((k 0).natAbs : ℤ), k 1] = oneAddFreqSq k := by
    rw [oneAddFreqSq_def, oneAddFreqSq_def, freqSq_def, freqSq_def, vec2_zero, vec2_one,
      Int.cast_natCast, hsq]
  by_cases hb : k 1 = 0
  · rw [hsol]; by_cases ha : k 0 = 0
    · simp only [mizohataOddSol, hb, ha, ↓reduceIte, norm_zero]
      have := oneAddFreqSq_rpow_pos s k; positivity
    · have hdiv : ‖f k / (Complex.I * (k 0 : ℂ))‖ ≤ ‖f k‖ := by
        rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
        exact div_le_self (norm_nonneg _) (by exact_mod_cast Int.one_le_abs ha)
      have hfac1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k 0).natAbs * ((k 0).natAbs.factorial : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
          (by exact_mod_cast Nat.factorial_pos (k 0).natAbs)
      simp only [mizohataOddSol, hb, ha, ↓reduceIte]
      exact (hdiv.trans (hf_bound k)).trans (by
        calc B * oneAddFreqSq k ^ s ≤ B * ((2 : ℝ) ^ (k 0).natAbs *
              ((k 0).natAbs.factorial : ℝ)) * oneAddFreqSq k ^ s :=
            mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hB hfac1)
              (oneAddFreqSq_rpow_pos s k).le
          _ = _ := by ring)
  · let w : ℕ → ℝ := fun n ↦ oneAddFreqSq ![((n : ℕ) : ℤ), k 1] ^ s
    have hw_mono : Monotone w := fun a b hab ↦ Real.rpow_le_rpow (oneAddFreqSq_pos _).le (by
      rw [oneAddFreqSq_def, oneAddFreqSq_def, freqSq_def, freqSq_def, vec2_zero, vec2_one,
        vec2_zero, vec2_one, Int.cast_natCast, Int.cast_natCast]
      linarith [pow_le_pow_left₀ (Nat.cast_nonneg a : (0 : ℝ) ≤ a) (Nat.cast_le.2 hab) 2]) hs0
    have hbc_abs : (1 : ℝ) ≤ |(k 1 : ℝ)| := by exact_mod_cast Int.one_le_abs hb
    have hc : ‖(2 : ℂ) / (k 1 : ℂ)‖ ≤ 2 := by
      rw [norm_div, Complex.norm_ofNat, Complex.norm_intCast]
      exact div_le_self (by norm_num) hbc_abs
    have hu1 : ‖Complex.I * f ![0, k 1] / (k 1 : ℂ)‖ ≤ 2 * B * w 1 := by
      have hdiv : ‖Complex.I * f ![0, k 1] / (k 1 : ℂ)‖ ≤ ‖f ![0, k 1]‖ := by
        rw [norm_div, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast]
        exact div_le_self (norm_nonneg _) hbc_abs
      have hw01 := mul_le_mul_of_nonneg_left (hw_mono (by omega : 0 ≤ 1)) hB
      have hw1 : 0 ≤ B * w 1 := mul_nonneg hB (oneAddFreqSq_rpow_pos s _).le
      exact hdiv.trans ((hf_bound ![0, k 1]).trans (hw01.trans (by linarith)))
    have hray := norm_mizohataRay_le (u₀ := (0 : ℂ))
      (u₁ := Complex.I * f ![0, k 1] / (k 1 : ℂ)) (c := 2 / (k 1 : ℂ))
      (g := fun n ↦ Complex.I * f ![((n : ℕ) : ℤ), k 1]) hB hc hw_mono
      (fun n ↦ one_le_oneAddFreqSq_rpow hs0 _)
      (by rw [norm_zero]; exact mul_nonneg hB (oneAddFreqSq_rpow_pos s _).le) hu1
      (fun n ↦ by rw [norm_mul, Complex.norm_I, one_mul]; exact hf_bound ![((n : ℕ) : ℤ), k 1])
      (k 0).natAbs
    have hnorm_sol : ‖u k‖ = ‖mizohataOddRay f (k 1) (k 0).natAbs‖ := by
      rw [hsol]; by_cases ha : 0 ≤ k 0 <;> simp [mizohataOddSol, hb, ha]
    rw [hnorm_sol]; exact hray.trans_eq (by dsimp only [w, s]; rw [hfreq_abs])

/-- For `m ≥ 0`, the unique `x₁`-odd solution belongs to `MemExpFactorialDual 2`. -/
theorem prop2_repaired_nonneg {m : ℝ} (hm : 0 ≤ m) {f : FormalSeries}
    (hf : MemRealSobolev m f) (heven : IsEvenX1 f) (hf0 : f 0 = 0)
    {u : FormalSeries} (hu_odd : IsOddX1 u) (hu_eq : mizohataOp u = f) :
    MemExpFactorialDual 2 u := by
  obtain ⟨C, hC0, hC⟩ := (prop2_repaired_sobolev hf heven hf0).2 u hu_odd hu_eq
  exact ⟨C, hC0, fun k ↦ by simpa [max_eq_left (by linarith : -m / 2 ≤ 0)] using hC k⟩

/-- Sharp $H^{-\infty}$ growth estimate for the inhomogeneous periodic Mizohata equation. -/
theorem prop2_repaired_hNegInfty {f : FormalSeries}
    (hf : MemHNegInfty f) (heven : IsEvenX1 f) (hf0 : f 0 = 0) :
    (∃! u : FormalSeries, IsOddX1 u ∧ mizohataOp u = f) ∧
      ∀ u : FormalSeries, IsOddX1 u → mizohataOp u = f →
        ∃ l : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin 2 → ℤ,
          ‖u k‖ ≤ C * (2 : ℝ) ^ (k 0).natAbs * ((k 0).natAbs.factorial : ℝ) *
            oneAddFreqSq k ^ l := by
  refine ⟨prop2_existsUnique_formal heven hf0, fun u hu_odd hu_eq ↦ ?_⟩
  rcases (memHNegInfty_def f).1 hf with ⟨m, hm⟩
  obtain ⟨C, hC0, hC⟩ := (prop2_repaired_sobolev hm heven hf0).2 u hu_odd hu_eq
  let l : ℕ := Nat.ceil (max 0 (-m / 2))
  refine ⟨l, C, hC0, fun k ↦ (hC k).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  rw [← Real.rpow_natCast (oneAddFreqSq k) l]
  exact Real.rpow_le_rpow_of_exponent_le (one_le_oneAddFreqSq k) (Nat.le_ceil _)

end MizohataOperator

/-! ### 3. Homogeneous Mizohata Equation (Proposition 3) -/

section HomogeneousMizohata

private def mizohataHomRay (u₀ u₁ : ℤ → ℂ) (b : ℤ) : ℕ → ℂ :=
  mizohataRay (u₀ b) (u₁ b) (2 / (b : ℂ)) (fun _ ↦ 0)
private def mizohataHomSol (u₀ u₁ : ℤ → ℂ) (k : Fin 2 → ℤ) : ℂ :=
  if k 1 = 0 then (if k 0 = 0 then u₀ 0 else 0) else mizohataHomRay u₀ u₁ (k 1) (k 0).natAbs
private theorem mizohataHomSol_isEvenX1 (u₀ u₁ : ℤ → ℂ) : IsEvenX1 (mizohataHomSol u₀ u₁) := by
  rw [isEvenX1_iff_coords]; intro a b
  simp only [mizohataHomSol, vec2_one, vec2_zero, neg_eq_zero, Int.natAbs_neg]; rfl
private theorem mizohataHomSol_mk_nat (u₀ u₁ : ℤ → ℂ) {b : ℤ} (hb : b ≠ 0) (n : ℕ) :
    mizohataHomSol u₀ u₁ ![((n : ℕ) : ℤ), b] = mizohataHomRay u₀ u₁ b n := by
  simp only [mizohataHomSol, vec2_one, vec2_zero, hb, ↓reduceIte, Int.natAbs_natCast]

private theorem mizohataOp_mizohataHomSol (u₀ u₁ : ℤ → ℂ) :
    mizohataOp (mizohataHomSol u₀ u₁) = 0 := by
  have heven := mizohataHomSol_isEvenX1 u₀ u₁
  ext k; rw [show k = ![k 0, k 1] by ext i; fin_cases i <;> rfl, Pi.zero_apply]
  have hnonneg : ∀ (n : ℕ) (b : ℤ),
      mizohataOp (mizohataHomSol u₀ u₁) ![((n : ℕ) : ℤ), b] = 0 := fun n b ↦ by
    by_cases hb : b = 0
    · subst hb; rw [mizohataOp_apply_right_zero]; rcases n with _ | n
      · simp
      · have hne : (((n + 1 : ℕ) : ℤ)) ≠ 0 := by omega
        rw [mizohataHomSol, vec2_one, vec2_zero, ite_eq_left rfl, ite_eq_right hne, mul_zero]
    · have hrec_op := (mizohataOp_apply_eq_iff_recurrence (mizohataHomSol u₀ u₁) 0 n b hb).2
      rw [Pi.zero_apply, mul_zero, add_zero] at hrec_op; apply hrec_op; rcases n with _ | n
      · simp [(isEvenX1_iff_coords _).1 heven 1 b]
      · have hrec := mizohataRay_succ_succ (u₀ b) (u₁ b) (2 / (b : ℂ)) (fun _ ↦ 0) n
        change mizohataHomRay u₀ u₁ b (n + 2) = (2 / (b : ℂ)) * (((n + 1 : ℕ) : ℂ) *
          mizohataHomRay u₀ u₁ b (n + 1) + 0) + mizohataHomRay u₀ u₁ b n at hrec
        rw [show ((n + 1 : ℕ) : ℤ) + 1 = ((n + 2 : ℕ) : ℤ) by omega,
          show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by omega, mizohataHomSol_mk_nat u₀ u₁ hb (n + 2),
          mizohataHomSol_mk_nat u₀ u₁ hb (n + 1), mizohataHomSol_mk_nat u₀ u₁ hb n]
        simpa [add_zero] using hrec
  by_cases h0 : 0 ≤ k 0
  · rw [show k 0 = ((k 0).toNat : ℤ) from (Int.toNat_of_nonneg h0).symm]; exact hnonneg _ _
  · have hodd_k := (isOddX1_iff_coords _).1 heven.mizohataOp_isOddX1 (k 0) (k 1)
    rw [show -k 0 = ((-k 0).toNat : ℤ) from (Int.toNat_of_nonneg (by omega)).symm,
      hnonneg (-k 0).toNat (k 1)] at hodd_k; exact neg_eq_zero.1 hodd_k.symm

private theorem x1Slice_mizohataHomSol_zero (u₀ u₁ : ℤ → ℂ) :
    x1Slice (mizohataHomSol u₀ u₁) 0 = u₀ := by
  ext b; by_cases hb : b = 0 <;> simp [x1Slice_apply, mizohataHomSol, hb, mizohataHomRay,
    mizohataRay_zero]
private theorem x1Slice_mizohataHomSol_one {u₀ u₁ : ℤ → ℂ} (hu10 : u₁ 0 = 0) :
    x1Slice (mizohataHomSol u₀ u₁) 1 = u₁ := by
  ext b; by_cases hb : b = 0 <;> simp [x1Slice_apply, mizohataHomSol, hb, hu10, mizohataHomRay,
    mizohataRay_one]

/-- Every formal periodic solution `u` of `mizohataOp u = 0` is even in `x₁`, and is uniquely
determined by `x1Slice u 0` and `x1Slice u 1`. -/
theorem prop3_isEvenX1_and_unique :
    (∀ u : FormalSeries, mizohataOp u = 0 → IsEvenX1 u) ∧
      ∀ u v : FormalSeries, mizohataOp u = 0 → mizohataOp v = 0 →
        x1Slice u 0 = x1Slice v 0 → x1Slice u 1 = x1Slice v 1 → u = v := by
  have heven_all : ∀ u : FormalSeries, mizohataOp u = 0 → IsEvenX1 u := fun u hu ↦ by
    rw [isEvenX1_iff_coords]; intro a b; by_cases hb : b = 0
    · subst hb; by_cases ha : a = 0
      · subst ha; simp
      · have hsolve (x : ℤ) (hx : x ≠ 0) : u ![x, 0] = 0 := by
          have h := congrFun hu ![x, 0]; rw [mizohataOp_apply_right_zero, Pi.zero_apply] at h
          exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero Complex.I_ne_zero
            (Int.cast_ne_zero.2 hx))
        rw [hsolve a ha, hsolve (-a) (neg_ne_zero.2 ha)]
    · have hnat : ∀ n : ℕ, u ![-(n : ℤ), b] = u ![(n : ℤ), b] := fun n ↦ by
        induction n using Nat.strong_induction_on with
        | ind n ih =>
            rcases n with _ | _ | n
            · simp
            · have h0 := (mizohataOp_apply_eq_iff_recurrence u 0 0 b hb).1 (congrFun hu ![0, b])
              simp only [Int.cast_zero, zero_mul, Pi.zero_apply, mul_zero, add_zero, zero_add,
                zero_sub] at h0; simpa using h0.symm
            · have hp := (mizohataOp_apply_eq_iff_recurrence u 0 (n + 1) b hb).1
                (congrFun hu ![((n + 1 : ℕ) : ℤ), b])
              have hm := (mizohataOp_apply_eq_iff_recurrence u 0 (-(n + 1 : ℤ)) b hb).1
                (congrFun hu ![-(n + 1 : ℤ), b])
              push_cast at hp hm; simp only [Pi.zero_apply, mul_zero, add_zero] at hp hm
              rw [show (n : ℤ) + 1 + 1 = ((n + 1 + 1 : ℕ) : ℤ) by push_cast; ring,
                show (n : ℤ) + 1 - 1 = (n : ℤ) by ring] at hp
              rw [show -((n : ℤ) + 1) + 1 = -(n : ℤ) by ring,
                show -((n : ℤ) + 1) - 1 = -((n + 1 + 1 : ℕ) : ℤ) by push_cast; ring] at hm
              have ih1 := ih (n + 1) (by omega); push_cast at ih1
              have hsol_m : u ![-((n + 1 + 1 : ℕ) : ℤ), b] = (2 / (b : ℂ)) * (((n : ℂ) + 1) *
                  u ![-(n + 1 : ℤ), b]) + u ![-(n : ℤ), b] := by
                push_cast at hm ⊢; linear_combination -hm
              rw [hsol_m, ih n (by omega), ih1]; push_cast at hp ⊢; exact hp.symm
      by_cases ha : 0 ≤ a
      · rw [show a = (a.natAbs : ℤ) from (Int.natAbs_of_nonneg ha).symm]; exact hnat a.natAbs
      · exact by simpa only [show ((-a).natAbs : ℤ) = -a by omega, neg_neg] using
          (hnat (-a).natAbs).symm
  refine ⟨heven_all, fun u v hu hv h0 h1 ↦ ?_⟩
  have hw : ∀ w : FormalSeries, mizohataOp w = 0 →
      w = mizohataHomSol (x1Slice w 0) (x1Slice w 1) := fun w hw ↦ by
    have hw_even := heven_all w hw; ext k; rw [show k = ![k 0, k 1] by ext i; fin_cases i <;> rfl]
    by_cases hb : k 1 = 0
    · rw [hb]; by_cases ha : k 0 = 0
      · simp [ha, mizohataHomSol, x1Slice_apply]
      · have h := congrFun hw ![k 0, 0]; rw [mizohataOp_apply_right_zero, Pi.zero_apply] at h
        simp [ha, (mul_eq_zero.1 h).resolve_left (mul_ne_zero Complex.I_ne_zero
          (Int.cast_ne_zero.2 ha)), mizohataHomSol]
    · have hnat : ∀ n : ℕ, w ![((n : ℕ) : ℤ), k 1] =
          mizohataHomRay (x1Slice w 0) (x1Slice w 1) (k 1) n := eq_mizohataRay_of_rec rfl rfl
        fun n ↦ by simpa [Nat.cast_add, add_assoc] using (mizohataOp_apply_eq_iff_recurrence
          w 0 (n + 1) (k 1) hb).1 (congrFun hw ![((n + 1 : ℕ) : ℤ), k 1])
      have hcast : w ![k 0, k 1] = w ![((k 0).natAbs : ℤ), k 1] := by
        by_cases ha : 0 ≤ k 0
        · rw [Int.natAbs_of_nonneg ha]
        · rw [← (isEvenX1_iff_coords w).1 hw_even (k 0) (k 1),
            show -k 0 = ((k 0).natAbs : ℤ) by omega]
      rw [hcast, hnat (k 0).natAbs]; simp only [mizohataHomSol, vec2_one, vec2_zero, hb, ↓reduceIte]
  rw [hw u hu, hw v hv, h0, h1]

/-- Existence and uniqueness for the homogeneous periodic Mizohata equation from slices. -/
theorem prop3_existsUnique_of_slices {u₀ u₁ : ℤ → ℂ} (hu10 : u₁ 0 = 0) :
    ∃! u : FormalSeries, mizohataOp u = 0 ∧ x1Slice u 0 = u₀ ∧ x1Slice u 1 = u₁ :=
  ⟨mizohataHomSol u₀ u₁, ⟨mizohataOp_mizohataHomSol u₀ u₁, x1Slice_mizohataHomSol_zero u₀ u₁,
      x1Slice_mizohataHomSol_one hu10⟩,
    fun _ ⟨hv, hv0, hv1⟩ ↦ prop3_isEvenX1_and_unique.2 _ _ hv (mizohataOp_mizohataHomSol u₀ u₁)
      (hv0.trans (x1Slice_mizohataHomSol_zero u₀ u₁).symm)
      (hv1.trans (x1Slice_mizohataHomSol_one hu10).symm)⟩

/-- Counterexample refuting $l_1^*(|k_1|!)$ membership for the homogeneous Mizohata equation. -/
theorem prop3_counterexample_not_memFactorialDual :
    let u₀ : ℤ → ℂ := 0
    let u₁ : ℤ → ℂ := exp1D 1
    (∀ k₂ : ℤ, ‖u₀ k₂‖ ≤ 1 ∧ ‖u₁ k₂‖ ≤ 1) ∧
      (∃! u : FormalSeries, mizohataOp u = 0 ∧ x1Slice u 0 = u₀ ∧ x1Slice u 1 = u₁) ∧
      ∀ u : FormalSeries, mizohataOp u = 0 → x1Slice u 0 = u₀ → x1Slice u 1 = u₁ →
        (∀ n : ℕ, 1 ≤ n → (2 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) ≤ ‖u ![n, 1]‖) ∧
          ¬ MemFactorialDual u := by
  let u₀ : ℤ → ℂ := 0; let u₁ : ℤ → ℂ := exp1D 1
  have hu10 : u₁ 0 = 0 := by simp [u₁]
  refine ⟨fun k₂ ↦ ⟨by simp, by by_cases h : k₂ = 1 <;> simp [h]⟩,
    prop3_existsUnique_of_slices hu10, fun u hu hu0 hu1 ↦ ?_⟩
  have hsol := prop3_isEvenX1_and_unique.2 u (mizohataHomSol u₀ u₁) hu
    (mizohataOp_mizohataHomSol u₀ u₁) (hu0.trans (x1Slice_mizohataHomSol_zero u₀ u₁).symm)
    (hu1.trans (x1Slice_mizohataHomSol_one hu10).symm)
  have hray : ∀ n : ℕ, u ![((n : ℕ) : ℤ), 1] = (growthLowerSeq n : ℂ) := fun n ↦ by
    rw [hsol, mizohataHomSol_mk_nat u₀ u₁ (by norm_num)]
    induction n using Nat.strong_induction_on with
    | ind n ih =>
        rcases n with _ | _ | n
        · simp [mizohataHomRay, mizohataRay_zero, growthLowerSeq, u₀]
        · simp [mizohataHomRay, mizohataRay_one, growthLowerSeq, u₁]
        · rw [mizohataHomRay, mizohataRay_succ_succ]
          change (2 / ((1 : ℤ) : ℂ)) * (((n + 1 : ℕ) : ℂ) * mizohataHomRay u₀ u₁ 1 (n + 1) +
            0) + mizohataHomRay u₀ u₁ 1 n = (growthLowerSeq (n + 2) : ℂ)
          rw [ih n (by omega), ih (n + 1) (by omega), growthLowerSeq]; push_cast; ring
  have hlow : ∀ n : ℕ, 1 ≤ n →
      (2 : ℝ) ^ (n - 1) * ((n - 1).factorial : ℝ) ≤ ‖u ![((n : ℕ) : ℤ), 1]‖ := fun n hn ↦ by
    rw [hray n, Complex.norm_real, Real.norm_of_nonneg (growthLowerSeq_nonneg n)]
    exact growthLowerSeq_ge n hn
  exact ⟨hlow, not_memFactorialDual_of_lower u hlow⟩

/-- Sharp $2^{|k_1|} |k_1|!$ growth estimate for the homogeneous periodic Mizohata equation. -/
theorem prop3_repaired_expFactorialDual {u : FormalSeries} (hu : mizohataOp u = 0)
    {B : ℝ} (hB : 0 ≤ B) (hbd : ∀ k₂ : ℤ, ‖x1Slice u 0 k₂‖ ≤ B ∧ ‖x1Slice u 1 k₂‖ ≤ B) :
    MemExpFactorialDual 2 u := by
  have h10 : x1Slice u 1 0 = 0 := by
    have h := congrFun hu ![1, 0]; rw [mizohataOp_apply_right_zero, Pi.zero_apply] at h
    exact (mul_eq_zero.1 h).resolve_left (mul_ne_zero Complex.I_ne_zero
      (Int.cast_ne_zero.2 one_ne_zero))
  have hsol := prop3_isEvenX1_and_unique.2 u _ hu (mizohataOp_mizohataHomSol _ _)
    (x1Slice_mizohataHomSol_zero _ _).symm (x1Slice_mizohataHomSol_one h10).symm
  refine ⟨B, hB, fun k ↦ ?_⟩; by_cases hb : k 1 = 0
  · have hk : k = ![k 0, 0] := by ext i; fin_cases i <;> [rfl; exact hb]
    have hval : u k = if k 0 = 0 then x1Slice u 0 0 else 0 := by
      rw [hk, hsol]; simp [mizohataHomSol, x1Slice_apply]
    rw [hval]; split_ifs
    · have hfac1 : (1 : ℝ) ≤ (2 : ℝ) ^ (k 0).natAbs * ((k 0).natAbs.factorial : ℝ) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num))
          (by exact_mod_cast Nat.factorial_pos (k 0).natAbs)
      exact (hbd 0).1.trans ((le_mul_of_one_le_right hB hfac1).trans_eq (by ring))
    · rw [norm_zero]; positivity
  · have hk : k = ![k 0, k 1] := by ext i; fin_cases i <;> rfl
    have hval : u k = mizohataHomRay (x1Slice u 0) (x1Slice u 1) (k 1) (k 0).natAbs := by
      conv_lhs => rw [hk, hsol]; simp [mizohataHomSol, hb]
    have hc : ‖(2 : ℂ) / (k 1 : ℂ)‖ ≤ 2 := by
      rw [norm_div, Complex.norm_ofNat, Complex.norm_intCast]
      exact div_le_self (by norm_num) (by exact_mod_cast Int.one_le_abs hb)
    have hray := norm_mizohataRay_le (u₀ := x1Slice u 0 (k 1)) (u₁ := x1Slice u 1 (k 1))
      (c := 2 / (k 1 : ℂ)) (g := fun _ ↦ 0) hB hc monotone_const (fun _ ↦ le_rfl)
      (by simpa using (hbd (k 1)).1) (by have := (hbd (k 1)).2; linarith)
      (fun _ ↦ by rw [norm_zero]; exact mul_nonneg hB one_pos.le) (k 0).natAbs
    rw [hval]; change ‖mizohataRay (x1Slice u 0 (k 1)) (x1Slice u 1 (k 1)) (2 / (k 1 : ℂ))
      (fun _ ↦ 0) (k 0).natAbs‖ ≤ _; simpa only [mul_one] using hray

end HomogeneousMizohata

/-! ### 4. General Differential-Trigonometric Operators and Proposition 4 -/

section GeneralOperators

/-- Rectangular frequency support `[-s₁, s₁] × [-s₂, s₂]`. -/
def trigBox (s₁ s₂ : ℕ) : Finset (Fin 2 → ℤ) :=
  ((Finset.Icc (-(s₁ : ℤ)) s₁) ×ˢ (Finset.Icc (-(s₂ : ℤ)) s₂)).image fun p : ℤ × ℤ ↦ ![p.1, p.2]

/-- Membership characterization of `trigBox`. -/
@[simp] theorem mem_trigBox (s₁ s₂ : ℕ) (n : Fin 2 → ℤ) :
    n ∈ trigBox s₁ s₂ ↔ -(s₁ : ℤ) ≤ n 0 ∧ n 0 ≤ s₁ ∧ -(s₂ : ℤ) ≤ n 1 ∧ n 1 ≤ s₂ := by
  rw [trigBox, Finset.mem_image]; constructor
  · rintro ⟨⟨a, b⟩, hab, rfl⟩
    simp only [Finset.mem_product, Finset.mem_Icc] at hab; simp [hab.1, hab.2]
  · rintro ⟨h0l, h0u, h1l, h1u⟩
    exact ⟨(n 0, n 1), Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨h0l, h0u⟩,
      Finset.mem_Icc.2 ⟨h1l, h1u⟩⟩, by ext i; fin_cases i <;> rfl⟩

/-- General differential-trigonometric operator `∑ n ∈ trigBox s₁ s₂, e^{i n·x} P_n(-i ∂) u`. -/
def genTrigOp (s₁ s₂ : ℕ) (P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ)
    (u : FormalSeries) : FormalSeries :=
  ∑ n ∈ trigBox s₁ s₂, shiftFourier n (polyOp (P n) u)
/-- Definitional unfolding of `genTrigOp`. -/
theorem genTrigOp_def (s₁ s₂ : ℕ) (P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ) (u : FormalSeries) :
    genTrigOp s₁ s₂ P u = ∑ n ∈ trigBox s₁ s₂, shiftFourier n (polyOp (P n) u) := by rfl
/-- Fourier-mode evaluation of `genTrigOp`. -/
@[simp] theorem genTrigOp_apply (s₁ s₂ : ℕ) (P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ)
    (u : FormalSeries) (k : Fin 2 → ℤ) :
    genTrigOp s₁ s₂ P u k =
      ∑ n ∈ trigBox s₁ s₂, MvPolynomial.eval (fun i ↦ ((k i - n i : ℤ) : ℂ)) (P n) * u (k - n) := by
  rw [genTrigOp_def, Finset.sum_apply]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [shiftFourier_apply, polyOp_apply]; rfl
/-- `genTrigOp s₁ s₂ P 0 = 0`. -/
@[simp] theorem genTrigOp_zero (s₁ s₂ : ℕ) (P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ) :
    genTrigOp s₁ s₂ P 0 = 0 := funext fun k ↦ by simp
/-- Additivity of `genTrigOp`. -/
theorem genTrigOp_add (s₁ s₂ : ℕ) (P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ)
    (u v : FormalSeries) :
    genTrigOp s₁ s₂ P (u + v) = genTrigOp s₁ s₂ P u + genTrigOp s₁ s₂ P v :=
  funext fun k ↦ by simp only [genTrigOp_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]
/-- Subtraction compatibility of `genTrigOp`. -/
theorem genTrigOp_sub (s₁ s₂ : ℕ) (P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ)
    (u v : FormalSeries) :
    genTrigOp s₁ s₂ P (u - v) = genTrigOp s₁ s₂ P u - genTrigOp s₁ s₂ P v :=
  funext fun k ↦ by simp only [genTrigOp_apply, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
/-- Homogeneity of `genTrigOp`. -/
theorem genTrigOp_smul (s₁ s₂ : ℕ) (P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ)
    (c : ℂ) (u : FormalSeries) :
    genTrigOp s₁ s₂ P (c • u) = c • genTrigOp s₁ s₂ P u :=
  funext fun k ↦ by
    simp only [genTrigOp_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by ring

/-- `mizohataOp` is a concrete instance of `genTrigOp 1 0`. -/
theorem mizohataOp_eq_genTrigOp (u : FormalSeries) :
    let P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ := fun n ↦
      if n = 0 then MvPolynomial.C Complex.I * MvPolynomial.X 0
      else if n = ![1, 0] then MvPolynomial.C (Complex.I / 2) * MvPolynomial.X 1
      else MvPolynomial.C (-Complex.I / 2) * MvPolynomial.X 1
    mizohataOp u = genTrigOp 1 0 P u := by
  intro P; ext k
  have hbox : trigBox 1 0 = {0, ![1, 0], ![-1, 0]} := by
    ext n; rw [mem_trigBox]
    simp only [Nat.cast_one, Nat.cast_zero, neg_zero, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨fun ⟨h0l, h0u, h1l, h1u⟩ ↦ ?_, fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩
    have h1 : n 1 = 0 := by omega
    rcases (by omega : n 0 = 0 ∨ n 0 = 1 ∨ n 0 = -1) with h | h | h <;>
      [left; (right; left); (right; right)] <;> (ext i; fin_cases i <;> [exact h; exact h1])
  have hne01 : (0 : Fin 2 → ℤ) ≠ ![1, 0] := fun h ↦ by simpa using congrFun h 0
  have hne0m1 : (0 : Fin 2 → ℤ) ≠ ![-1, 0] := fun h ↦ by simpa using congrFun h 0
  have hne1m1 : (![1, 0] : Fin 2 → ℤ) ≠ ![-1, 0] := fun h ↦ by simpa using congrFun h 0
  have hk1 : k - ![1, 0] = ![k 0 - 1, k 1] := by ext i; fin_cases i <;> simp
  have hk2 : k - ![-1, 0] = ![k 0 + 1, k 1] := by ext i; fin_cases i <;> simp [sub_neg_eq_add]
  rw [genTrigOp_apply, hbox, Finset.sum_insert (by simp [hne01, hne0m1]),
    Finset.sum_insert (by simp [hne1m1]), Finset.sum_singleton]
  simp only [P, ↓reduceIte, hne01.symm, hne0m1.symm, hne1m1.symm, Pi.zero_apply, sub_zero, map_mul,
    MvPolynomial.eval_C, MvPolynomial.eval_X, mizohataOp_apply, hk1, hk2, vec2_one]; ring

/-- Integer non-vanishing hypothesis: `P n` has no roots in `ℤ × ℤ`. -/
def HasNoIntRoot (P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ) (s₁ s₂ : ℕ) : Prop :=
  ∀ n ∈ trigBox s₁ s₂, ∀ m : Fin 2 → ℤ, MvPolynomial.eval (fun i ↦ (m i : ℂ)) (P n) ≠ 0
/-- Definitional unfolding of `HasNoIntRoot`. -/
theorem hasNoIntRoot_def (P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ) (s₁ s₂ : ℕ) :
    HasNoIntRoot P s₁ s₂ ↔ ∀ n ∈ trigBox s₁ s₂, ∀ m : Fin 2 → ℤ,
      MvPolynomial.eval (fun i ↦ (m i : ℂ)) (P n) ≠ 0 := by rfl
/-- Characterization of `HasNoIntRoot`. -/
@[simp, grind =] theorem hasNoIntRoot_iff (P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ) (s₁ s₂ : ℕ) :
    HasNoIntRoot P s₁ s₂ ↔ ∀ n ∈ trigBox s₁ s₂, ∀ m : Fin 2 → ℤ,
      MvPolynomial.eval (fun i ↦ (m i : ℂ)) (P n) ≠ 0 := by rfl

private def periodicZeroSumBase (s : ℕ) (r : ℤ) : ℂ :=
  if r = 2 * (s : ℤ) - 1 then 1 else if r = 2 * (s : ℤ) then -1 else 0
private def periodicZeroSumSeq (s : ℕ) (x : ℤ) : ℂ :=
  periodicZeroSumBase s (x.emod (2 * (s : ℤ) + 1))

private theorem sum_periodicZeroSumSeq (s : ℕ) (hs : 2 ≤ s) (k₀ : ℤ) :
    ∑ n₀ ∈ Finset.Icc (-(s : ℤ)) s, periodicZeroSumSeq s (k₀ - n₀) = 0 := by
  let M : ℤ := 2 * (s : ℤ) + 1; have hM : 0 < M := by dsimp only [M]; omega
  let f : ℤ → ℤ := fun n₀ ↦ (k₀ - n₀).emod M
  have hf_inj : Set.InjOn f ↑(Finset.Icc (-(s : ℤ)) s) := fun n₁ hn₁ n₂ hn₂ hfn ↦ by
    simp only [Finset.mem_coe, Finset.mem_Icc] at hn₁ hn₂
    have ha := Int.emod_add_mul_ediv (k₀ - n₁) M; have hb := Int.emod_add_mul_ediv (k₀ - n₂) M
    have hmul : M * ((k₀ - n₁) / M - (k₀ - n₂) / M) = n₂ - n₁ := by
      have : (k₀ - n₁) % M = (k₀ - n₂) % M := hfn; linarith
    have hq0 : (k₀ - n₁) / M - (k₀ - n₂) / M = 0 := by
      by_contra hqne
      rcases (by omega : 1 ≤ (k₀ - n₁) / M - (k₀ - n₂) / M ∨
          (k₀ - n₁) / M - (k₀ - n₂) / M ≤ -1) with h | h
      · have : M ≤ M * ((k₀ - n₁) / M - (k₀ - n₂) / M) := by nlinarith
        dsimp only [M] at *; omega
      · have : M * ((k₀ - n₁) / M - (k₀ - n₂) / M) ≤ -M := by nlinarith
        dsimp only [M] at *; omega
    rw [hq0, mul_zero] at hmul; omega
  have him : Finset.image f (Finset.Icc (-(s : ℤ)) s) = Finset.Ico 0 M := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun _ _ ↦ Finset.mem_Ico.2
      ⟨Int.emod_nonneg _ hM.ne', Int.emod_lt_of_pos _ hM⟩) ?_
    rw [Finset.card_image_of_injOn hf_inj]
    simp only [Int.card_Ico, Int.card_Icc, sub_zero, M]; omega
  have hsum : ∑ n₀ ∈ Finset.Icc (-(s : ℤ)) s, periodicZeroSumSeq s (k₀ - n₀) =
      ∑ r ∈ Finset.Ico 0 M, periodicZeroSumBase s r := by
    simp only [periodicZeroSumSeq, ← him]; exact (Finset.sum_image hf_inj).symm
  have hm1 : 2 * (s : ℤ) - 1 ∈ Finset.Ico 0 M := by rw [Finset.mem_Ico]; dsimp only [M]; omega
  have hm2 : 2 * (s : ℤ) ∈ Finset.Ico 0 M := by rw [Finset.mem_Ico]; dsimp only [M]; omega
  have hdec : ∀ r ∈ Finset.Ico 0 M, periodicZeroSumBase s r =
      (if r = 2 * (s : ℤ) - 1 then (1 : ℂ) else 0) +
        (if r = 2 * (s : ℤ) then (-1 : ℂ) else 0) := fun r _ ↦ by
    dsimp only [periodicZeroSumBase]; split_ifs <;> first | omega | simp
  rw [hsum, Finset.sum_congr rfl hdec, Finset.sum_add_distrib]; simp [hm1, hm2]

private theorem periodicZeroSumSeq_eq_zero_of_le {s : ℕ} (hs : 2 ≤ s) {p : ℤ}
    (hp0 : 0 ≤ p) (hps : p ≤ (s : ℤ)) : periodicZeroSumSeq s p = 0 := by
  rw [periodicZeroSumSeq, show p.emod (2 * (s : ℤ) + 1) = p from Int.emod_eq_of_lt hp0 (by omega)]
  dsimp only [periodicZeroSumBase]; split_ifs <;> first | rfl | omega

private theorem periodicZeroSumSeq_eval_top {s : ℕ} (hs : 2 ≤ s) :
    periodicZeroSumSeq s (2 * (s : ℤ) - 1) = 1 := by
  rw [periodicZeroSumSeq, show (2 * (s : ℤ) - 1).emod (2 * (s : ℤ) + 1) = 2 * (s : ℤ) - 1 from
    Int.emod_eq_of_lt (by omega) (by omega)]
  simp [periodicZeroSumBase]

private theorem trigBox_sum_eq (s₁ s₂ : ℕ) (g : (Fin 2 → ℤ) → ℂ) :
    ∑ n ∈ trigBox s₁ s₂, g n =
      ∑ n₀ ∈ Finset.Icc (-(s₁ : ℤ)) s₁, ∑ n₁ ∈ Finset.Icc (-(s₂ : ℤ)) s₂, g ![n₀, n₁] := by
  rw [trigBox, Finset.sum_image, Finset.sum_product]
  intro p _ q _ hpq; ext <;> [exact congrFun hpq 0; exact congrFun hpq 1]

/-- Counterexample refuting `s₁ + 1` columns and `s₂ + 1` rows uniqueness for `genTrigOp`
whenever `2 ≤ s₁`. -/
theorem prop4_counterexample_cols {s₁ : ℕ} (hs₁ : 2 ≤ s₁) (s₂ : ℕ) :
    let P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ := fun _ ↦ 1
    HasNoIntRoot P s₁ s₂ ∧ ∃ u : FormalSeries, genTrigOp s₁ s₂ P u = 0 ∧
      (∀ p : ℤ, 0 ≤ p → p ≤ (s₁ : ℤ) → x1Slice u p = 0) ∧
      (∀ q : ℤ, 0 ≤ q → q ≤ (s₂ : ℤ) → x2Slice u q = 0) ∧
      (∀ p q : ℤ, 1 ≤ p → p ≤ min (s₁ : ℤ) s₂ → 1 ≤ q → q ≤ min (s₁ : ℤ) s₂ →
        pair1D (x2Slice u q) (exp1D p) = pair1D (x1Slice u p) (exp1D q)) ∧
      u ![2 * (s₁ : ℤ) - 1, (s₂ : ℤ) + 1] = 1 ∧ u ≠ 0 := by
  let P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ := fun _ ↦ 1
  let u : FormalSeries := fun k ↦ if k 1 = (s₂ : ℤ) + 1 then periodicZeroSumSeq s₁ (k 0) else 0
  refine ⟨fun _ _ _ ↦ by simp, u, ?_, ?_, ?_, fun p q _ _ _ _ ↦
      pair1D_x2Slice_eq_pair1D_x1Slice u p q, ?_, fun h0 ↦ ?_⟩
  · ext k; rw [genTrigOp_apply, trigBox_sum_eq, Finset.sum_comm]
    simp only [map_one, one_mul, Pi.zero_apply]; refine Finset.sum_eq_zero fun n₁ _ ↦ ?_
    by_cases hk1 : k 1 - n₁ = (s₂ : ℤ) + 1
    · have hrow : ∀ n₀ ∈ Finset.Icc (-(s₁ : ℤ)) s₁,
          u (k - ![n₀, n₁]) = periodicZeroSumSeq s₁ (k 0 - n₀) := fun n₀ _ ↦ by
        dsimp only [u]; rw [Pi.sub_apply, Pi.sub_apply, vec2_zero, vec2_one, ite_eq_left hk1]
      rw [Finset.sum_congr rfl hrow]; exact sum_periodicZeroSumSeq s₁ hs₁ (k 0)
    · exact Finset.sum_eq_zero fun n₀ _ ↦ by
        dsimp only [u]; rw [Pi.sub_apply, vec2_one]; exact ite_eq_right hk1
  · intro p hp0 hps1; ext q; by_cases hq : q = (s₂ : ℤ) + 1
    · simp only [x1Slice_apply, u, vec2_zero, vec2_one, hq, ↓reduceIte, Pi.zero_apply,
        periodicZeroSumSeq_eq_zero_of_le hs₁ hp0 hps1]
    · simp [x1Slice_apply, u, hq]
  · intro q _ hqs2; ext p; simp [x2Slice_apply, u, show q ≠ (s₂ : ℤ) + 1 by omega]
  · simp [u, periodicZeroSumSeq_eval_top hs₁]
  · have h1 := congrFun h0 ![2 * (s₁ : ℤ) - 1, (s₂ : ℤ) + 1]
    simp [u, periodicZeroSumSeq_eval_top hs₁] at h1

/-- Symmetric counterexample refuting `s₁ + 1` columns and `s₂ + 1` rows uniqueness for
`genTrigOp` whenever `2 ≤ s₂`. -/
theorem prop4_counterexample_rows (s₁ : ℕ) {s₂ : ℕ} (hs₂ : 2 ≤ s₂) :
    let P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ := fun _ ↦ 1
    HasNoIntRoot P s₁ s₂ ∧ ∃ u : FormalSeries, genTrigOp s₁ s₂ P u = 0 ∧
      (∀ p : ℤ, 0 ≤ p → p ≤ (s₁ : ℤ) → x1Slice u p = 0) ∧
      (∀ q : ℤ, 0 ≤ q → q ≤ (s₂ : ℤ) → x2Slice u q = 0) ∧
      (∀ p q : ℤ, 1 ≤ p → p ≤ min (s₁ : ℤ) s₂ → 1 ≤ q → q ≤ min (s₁ : ℤ) s₂ →
        pair1D (x2Slice u q) (exp1D p) = pair1D (x1Slice u p) (exp1D q)) ∧
      u ![(s₁ : ℤ) + 1, 2 * (s₂ : ℤ) - 1] = 1 ∧ u ≠ 0 := by
  let P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ := fun _ ↦ 1
  let u : FormalSeries := fun k ↦ if k 0 = (s₁ : ℤ) + 1 then periodicZeroSumSeq s₂ (k 1) else 0
  refine ⟨fun _ _ _ ↦ by simp, u, ?_, ?_, ?_, fun p q _ _ _ _ ↦
      pair1D_x2Slice_eq_pair1D_x1Slice u p q, ?_, fun h0 ↦ ?_⟩
  · ext k; rw [genTrigOp_apply, trigBox_sum_eq]; simp only [map_one, one_mul, Pi.zero_apply]
    refine Finset.sum_eq_zero fun n₀ _ ↦ ?_
    by_cases hk0 : k 0 - n₀ = (s₁ : ℤ) + 1
    · have hcol : ∀ n₁ ∈ Finset.Icc (-(s₂ : ℤ)) s₂,
          u (k - ![n₀, n₁]) = periodicZeroSumSeq s₂ (k 1 - n₁) := fun n₁ _ ↦ by
        dsimp only [u]; rw [Pi.sub_apply, Pi.sub_apply, vec2_zero, vec2_one, ite_eq_left hk0]
      rw [Finset.sum_congr rfl hcol]; exact sum_periodicZeroSumSeq s₂ hs₂ (k 1)
    · exact Finset.sum_eq_zero fun n₁ _ ↦ by
        dsimp only [u]; rw [Pi.sub_apply, vec2_zero]; exact ite_eq_right hk0
  · intro p _ hps1; ext q; simp [x1Slice_apply, u, show p ≠ (s₁ : ℤ) + 1 by omega]
  · intro q hq0 hqs2; ext p; by_cases hp : p = (s₁ : ℤ) + 1
    · simp only [x2Slice_apply, u, vec2_zero, vec2_one, hp, ↓reduceIte, Pi.zero_apply,
        periodicZeroSumSeq_eq_zero_of_le hs₂ hq0 hqs2]
    · simp [x2Slice_apply, u, hp]
  · simp [u, periodicZeroSumSeq_eval_top hs₂]
  · have h1 := congrFun h0 ![(s₁ : ℤ) + 1, 2 * (s₂ : ℤ) - 1]
    simp [u, periodicZeroSumSeq_eval_top hs₂] at h1

/-- Explicit `s₁ = 2, s₂ = 2` underdeterminacy counterexample for `genTrigOp`. -/
theorem prop4_counterexample_two_two :
    let P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ := fun _ ↦ 1
    HasNoIntRoot P 2 2 ∧ ∃ u : FormalSeries, genTrigOp 2 2 P u = 0 ∧
      (∀ p : ℤ, 0 ≤ p → p ≤ 2 → x1Slice u p = 0) ∧
      (∀ q : ℤ, 0 ≤ q → q ≤ 2 → x2Slice u q = 0) ∧ u ![3, 3] = 1 ∧ u ≠ 0 := by
  obtain ⟨hP, u, hu, hc, hr, _, hval, hne⟩ := prop4_counterexample_cols (s₁ := 2) le_rfl 2
  exact ⟨hP, u, hu, hc, hr, by simpa using hval, hne⟩

private def distStrip (w : ℕ) (x : ℤ) : ℕ :=
  if 0 ≤ x ∧ x < (w : ℤ) then 0
  else if (w : ℤ) ≤ x then (x - (w : ℤ)).toNat + 1 else (-x).toNat
private def stepEval (s : ℕ) (x : ℤ) : ℤ := if 2 * (s : ℤ) ≤ x then x - (s : ℤ) else x + (s : ℤ)
private def stepDir (s : ℕ) (x : ℤ) : ℤ := if 2 * (s : ℤ) ≤ x then -(s : ℤ) else (s : ℤ)
private def stepM (s₁ s₂ : ℕ) (k : Fin 2 → ℤ) : Fin 2 → ℤ :=
  ![stepEval s₁ (k 0), stepEval s₂ (k 1)]
private def stepNStar (s₁ s₂ : ℕ) (k : Fin 2 → ℤ) : Fin 2 → ℤ :=
  ![stepDir s₁ (k 0), stepDir s₂ (k 1)]

private theorem distStrip_eq_zero_iff (w : ℕ) (x : ℤ) :
    distStrip w x = 0 ↔ 0 ≤ x ∧ x < (w : ℤ) := by
  dsimp only [distStrip]; split_ifs with h1 h2
  · exact ⟨fun _ ↦ h1, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ absurd h (by simp), fun h ↦ absurd h h1⟩
  · exact ⟨fun h ↦ by omega, fun h ↦ absurd h h1⟩
private theorem stepEval_sub_stepDir (s : ℕ) (x : ℤ) : stepEval s x - stepDir s x = x := by
  dsimp only [stepEval, stepDir]; split_ifs <;> ring
private theorem stepM_sub_stepNStar (s₁ s₂ : ℕ) (k : Fin 2 → ℤ) :
    stepM s₁ s₂ k - stepNStar s₁ s₂ k = k := by
  ext i; fin_cases i <;> [exact stepEval_sub_stepDir s₁ (k 0); exact stepEval_sub_stepDir s₂ (k 1)]
private theorem stepNStar_mem_trigBox (s₁ s₂ : ℕ) (k : Fin 2 → ℤ) :
    stepNStar s₁ s₂ k ∈ trigBox s₁ s₂ := by
  rw [mem_trigBox, stepNStar, vec2_zero, vec2_one]; dsimp only [stepDir]; split_ifs <;> omega

private theorem distStrip_step_le (s : ℕ) {x n : ℤ}
    (hx : distStrip (2 * s) x ≠ 0) (hn_l : -(s : ℤ) ≤ n) (hn_u : n ≤ (s : ℤ)) :
    distStrip (2 * s) (stepEval s x - n) ≤ distStrip (2 * s) x ∧
      (n ≠ stepDir s x → distStrip (2 * s) (stepEval s x - n) < distStrip (2 * s) x) := by
  have hx_out : ¬ (0 ≤ x ∧ x < ((2 * s : ℕ) : ℤ)) := by rwa [← distStrip_eq_zero_iff]
  have hlt : n ≠ stepDir s x → distStrip (2 * s) (stepEval s x - n) < distStrip (2 * s) x := by
    intro hne; dsimp only [distStrip, stepEval, stepDir] at hx_out hne ⊢
    by_cases hx_hi : 2 * (s : ℤ) ≤ x <;> simp only [hx_hi, ↓reduceIte] at hne ⊢ <;>
      split_ifs <;> push_cast at * <;> omega
  refine ⟨?_, hlt⟩; by_cases h : n = stepDir s x
  · rw [h, stepEval_sub_stepDir]
  · exact (hlt h).le

private theorem distStrip_stepM_lt {s₁ s₂ : ℕ} {k n : Fin 2 → ℤ}
    (h0 : ¬ (0 ≤ k 0 ∧ k 0 < 2 * (s₁ : ℤ))) (h1 : ¬ (0 ≤ k 1 ∧ k 1 < 2 * (s₂ : ℤ)))
    (hn : n ∈ (trigBox s₁ s₂).erase (stepNStar s₁ s₂ k)) :
    distStrip (2 * s₁) ((stepM s₁ s₂ k - n) 0) + distStrip (2 * s₂) ((stepM s₁ s₂ k - n) 1) <
      distStrip (2 * s₁) (k 0) + distStrip (2 * s₂) (k 1) := by
  rw [Finset.mem_erase, mem_trigBox] at hn
  have hd0 := distStrip_step_le s₁ (x := k 0)
    (mt (distStrip_eq_zero_iff _ _).1 (by push_cast; exact h0)) hn.2.1 hn.2.2.1
  have hd1 := distStrip_step_le s₂ (x := k 1)
    (mt (distStrip_eq_zero_iff _ _).1 (by push_cast; exact h1)) hn.2.2.2.1 hn.2.2.2.2
  have hcoord : n 0 ≠ stepDir s₁ (k 0) ∨ n 1 ≠ stepDir s₂ (k 1) := by
    by_contra hcon; push Not at hcon
    exact hn.1 (by ext i; fin_cases i <;> [exact hcon.1; exact hcon.2])
  rcases hcoord with hne0 | hne1
  · exact add_lt_add_of_lt_of_le (hd0.2 hne0) hd1.1
  · exact add_lt_add_of_le_of_lt hd0.1 (hd1.2 hne1)

/-- Sharp homogeneous uniqueness for `genTrigOp` from `2 * s₁` columns and `2 * s₂` rows. -/
theorem prop4_repaired_zero_of_slices {s₁ s₂ : ℕ}
    {P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ} (hP : HasNoIntRoot P s₁ s₂)
    {u : FormalSeries} (hu : genTrigOp s₁ s₂ P u = 0)
    (hcols : ∀ p : ℤ, 0 ≤ p → p < 2 * (s₁ : ℤ) → x1Slice u p = 0)
    (hrows : ∀ q : ℤ, 0 ≤ q → q < 2 * (s₂ : ℤ) → x2Slice u q = 0) : u = 0 := by
  have hmain : ∀ N : ℕ, ∀ k : Fin 2 → ℤ,
      distStrip (2 * s₁) (k 0) + distStrip (2 * s₂) (k 1) = N → u k = 0 := fun N ↦ by
    induction N using Nat.strong_induction_on with
    | ind N ih =>
        intro k hN; by_cases h0 : 0 ≤ k 0 ∧ k 0 < 2 * (s₁ : ℤ)
        · rw [show k = ![k 0, k 1] by ext i; fin_cases i <;> rfl]
          exact congrFun (hcols (k 0) h0.1 h0.2) (k 1)
        · by_cases h1 : 0 ≤ k 1 ∧ k 1 < 2 * (s₂ : ℤ)
          · rw [show k = ![k 0, k 1] by ext i; fin_cases i <;> rfl]
            exact congrFun (hrows (k 1) h1.1 h1.2) (k 0)
          · have heq := congrFun hu (stepM s₁ s₂ k)
            rw [genTrigOp_apply, Pi.zero_apply,
              ← Finset.add_sum_erase _ _ (stepNStar_mem_trigBox s₁ s₂ k)] at heq
            have hsum0 : ∑ n ∈ (trigBox s₁ s₂).erase (stepNStar s₁ s₂ k),
                MvPolynomial.eval (fun i ↦ ((stepM s₁ s₂ k i - n i : ℤ) : ℂ)) (P n) *
                  u (stepM s₁ s₂ k - n) = 0 := Finset.sum_eq_zero fun n hn ↦ by
              rw [ih _ ((distStrip_stepM_lt h0 h1 hn).trans_eq hN) _ rfl, mul_zero]
            have hmn := stepM_sub_stepNStar s₁ s₂ k
            have hk_eq : (fun i ↦ ((stepM s₁ s₂ k i - stepNStar s₁ s₂ k i : ℤ) : ℂ)) =
                fun i ↦ (k i : ℂ) := funext fun i ↦ by
              have := congrFun hmn i; simp only [Pi.sub_apply] at this; rw [this]
            rw [hsum0, add_zero, hmn, hk_eq] at heq
            exact (mul_eq_zero.1 heq).resolve_left (hP _ (stepNStar_mem_trigBox s₁ s₂ k) k)
  ext k; exact hmain _ k rfl

/-- Sharp uniqueness for `genTrigOp` from `2 * s₁` columns and `2 * s₂` rows. -/
theorem prop4_repaired_unique {s₁ s₂ : ℕ}
    {P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ} (hP : HasNoIntRoot P s₁ s₂)
    {u v : FormalSeries} (hu : genTrigOp s₁ s₂ P u = 0) (hv : genTrigOp s₁ s₂ P v = 0)
    (hcols : ∀ p : ℤ, 0 ≤ p → p < 2 * (s₁ : ℤ) → x1Slice u p = x1Slice v p)
    (hrows : ∀ q : ℤ, 0 ≤ q → q < 2 * (s₂ : ℤ) → x2Slice u q = x2Slice v q) : u = v := by
  apply sub_eq_zero.1
  refine prop4_repaired_zero_of_slices hP (by rw [genTrigOp_sub, hu, hv, sub_zero])
    (fun p hp0 hps ↦ by rw [x1Slice_sub, hcols p hp0 hps, sub_self])
    (fun q hq0 hqs ↦ by rw [x2Slice_sub, hrows q hq0 hqs, sub_self])

private def reconstructAux (s₁ s₂ : ℕ)
    (P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ) (cols rows : ℤ → ℤ → ℂ) : (Fin 2 → ℤ) → ℂ :=
  WellFounded.fix (InvImage.wf (fun k : Fin 2 → ℤ ↦
      distStrip (2 * s₁) (k 0) + distStrip (2 * s₂) (k 1)) Nat.lt_wfRel.wf) fun k recFn ↦
    if _ : 0 ≤ k 0 ∧ k 0 < 2 * (s₁ : ℤ) then cols (k 0) (k 1)
    else if _ : 0 ≤ k 1 ∧ k 1 < 2 * (s₂ : ℤ) then rows (k 1) (k 0)
    else -(MvPolynomial.eval (fun i ↦ (k i : ℂ)) (P (stepNStar s₁ s₂ k)))⁻¹ *
      ∑ n ∈ (trigBox s₁ s₂).erase (stepNStar s₁ s₂ k),
        if hn : distStrip (2 * s₁) ((stepM s₁ s₂ k - n) 0) +
              distStrip (2 * s₂) ((stepM s₁ s₂ k - n) 1) <
            distStrip (2 * s₁) (k 0) + distStrip (2 * s₂) (k 1) then
          MvPolynomial.eval (fun i ↦ ((stepM s₁ s₂ k i - n i : ℤ) : ℂ)) (P n) *
            recFn (stepM s₁ s₂ k - n) hn
        else 0

private theorem reconstructAux_eq_cols {s₁ s₂ : ℕ}
    {P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ} {cols rows : ℤ → ℤ → ℂ}
    {k : Fin 2 → ℤ} (h0 : 0 ≤ k 0 ∧ k 0 < 2 * (s₁ : ℤ)) :
    reconstructAux s₁ s₂ P cols rows k = cols (k 0) (k 1) := by
  rw [reconstructAux, WellFounded.fix_eq]; split_ifs with h0'
  · rfl
  · exact absurd h0 h0'

private theorem reconstructAux_eq_rows {s₁ s₂ : ℕ}
    {P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ} {cols rows : ℤ → ℤ → ℂ}
    {k : Fin 2 → ℤ} (h0 : ¬ (0 ≤ k 0 ∧ k 0 < 2 * (s₁ : ℤ)))
    (h1 : 0 ≤ k 1 ∧ k 1 < 2 * (s₂ : ℤ)) :
    reconstructAux s₁ s₂ P cols rows k = rows (k 1) (k 0) := by
  rw [reconstructAux, WellFounded.fix_eq]; split_ifs <;> first | contradiction | rfl

private theorem reconstructAux_eq_rec {s₁ s₂ : ℕ}
    {P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ} {cols rows : ℤ → ℤ → ℂ}
    {k : Fin 2 → ℤ} (h0 : ¬ (0 ≤ k 0 ∧ k 0 < 2 * (s₁ : ℤ)))
    (h1 : ¬ (0 ≤ k 1 ∧ k 1 < 2 * (s₂ : ℤ))) :
    reconstructAux s₁ s₂ P cols rows k =
      -(MvPolynomial.eval (fun i ↦ (k i : ℂ)) (P (stepNStar s₁ s₂ k)))⁻¹ *
        ∑ n ∈ (trigBox s₁ s₂).erase (stepNStar s₁ s₂ k),
          MvPolynomial.eval (fun i ↦ ((stepM s₁ s₂ k i - n i : ℤ) : ℂ)) (P n) *
            reconstructAux s₁ s₂ P cols rows (stepM s₁ s₂ k - n) := by
  rw [reconstructAux, WellFounded.fix_eq]; split_ifs <;> try contradiction
  congr 1; refine Finset.sum_congr rfl fun n hn ↦ ?_
  have hlt := distStrip_stepM_lt h0 h1 hn
  split_ifs with hlt'
  · rfl
  · exact absurd hlt hlt'

/-- Sharp existence and uniqueness for `genTrigOp`: any compatible family of `2 * s₁` columns and
`2 * s₂` rows agreeing on `[0, 2 s₁) × [0, 2 s₂)` extends uniquely to `genTrigOp s₁ s₂ P u = 0`.
-/
theorem prop4_repaired_existsUnique {s₁ s₂ : ℕ}
    {P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ} (hP : HasNoIntRoot P s₁ s₂)
    (cols rows : ℤ → ℤ → ℂ)
    (hcompat : ∀ p q : ℤ, 0 ≤ p → p < 2 * (s₁ : ℤ) → 0 ≤ q → q < 2 * (s₂ : ℤ) →
      cols p q = rows q p) :
    ∃! u : FormalSeries, genTrigOp s₁ s₂ P u = 0 ∧
      (∀ p : ℤ, 0 ≤ p → p < 2 * (s₁ : ℤ) → x1Slice u p = cols p) ∧
      (∀ q : ℤ, 0 ≤ q → q < 2 * (s₂ : ℤ) → x2Slice u q = rows q) := by
  let u := reconstructAux s₁ s₂ P cols rows
  have hcols : ∀ p : ℤ, 0 ≤ p → p < 2 * (s₁ : ℤ) → x1Slice u p = cols p := fun p hp0 hps ↦
    funext fun _ ↦ reconstructAux_eq_cols (P := P) ⟨hp0, hps⟩
  have hrows : ∀ q : ℤ, 0 ≤ q → q < 2 * (s₂ : ℤ) → x2Slice u q = rows q := fun q hq0 hqs ↦ by
    ext p; by_cases hp : 0 ≤ p ∧ p < 2 * (s₁ : ℤ)
    · rw [x2Slice_apply, show u ![p, q] = cols p q from reconstructAux_eq_cols (P := P) hp,
        hcompat p q hp.1 hp.2 hq0 hqs]
    · exact reconstructAux_eq_rows (P := P) hp ⟨hq0, hqs⟩
  have hu_eq : genTrigOp s₁ s₂ P u = 0 := by
    ext m; rw [genTrigOp_apply, Pi.zero_apply]
    let k : Fin 2 → ℤ := ![if (s₁ : ℤ) ≤ m 0 then m 0 + (s₁ : ℤ) else m 0 - (s₁ : ℤ),
      if (s₂ : ℤ) ≤ m 1 then m 1 + (s₂ : ℤ) else m 1 - (s₂ : ℤ)]
    have h0_out : ¬ (0 ≤ k 0 ∧ k 0 < 2 * (s₁ : ℤ)) := by
      dsimp only [k]; rw [vec2_zero]; split_ifs <;> omega
    have h1_out : ¬ (0 ≤ k 1 ∧ k 1 < 2 * (s₂ : ℤ)) := by
      dsimp only [k]; rw [vec2_one]; split_ifs <;> omega
    have hm_eq : stepM s₁ s₂ k = m := by
      ext i; fin_cases i
      · change stepEval s₁ (k 0) = m 0; dsimp only [stepEval, k]; rw [vec2_zero]
        split_ifs <;> omega
      · change stepEval s₂ (k 1) = m 1; dsimp only [stepEval, k]; rw [vec2_one]
        split_ifs <;> omega
    have hmn := stepM_sub_stepNStar s₁ s₂ k; rw [hm_eq] at hmn
    have hrec := reconstructAux_eq_rec (P := P) (cols := cols) (rows := rows) h0_out h1_out
    rw [hm_eq] at hrec
    have hmul : MvPolynomial.eval (fun i ↦ (k i : ℂ)) (P (stepNStar s₁ s₂ k)) *
        (-(MvPolynomial.eval (fun i ↦ (k i : ℂ)) (P (stepNStar s₁ s₂ k)))⁻¹) = -1 := by
      field_simp [hP _ (stepNStar_mem_trigBox s₁ s₂ k) k]
    have hmain : MvPolynomial.eval (fun i ↦ (k i : ℂ)) (P (stepNStar s₁ s₂ k)) * u k +
        ∑ n ∈ (trigBox s₁ s₂).erase (stepNStar s₁ s₂ k),
          MvPolynomial.eval (fun i ↦ ((m i - n i : ℤ) : ℂ)) (P n) * u (m - n) = 0 := by
      change MvPolynomial.eval (fun i ↦ (k i : ℂ)) (P (stepNStar s₁ s₂ k)) *
        reconstructAux s₁ s₂ P cols rows k + _ = 0; rw [hrec, ← mul_assoc, hmul]; ring
    have hk_fun : (fun i ↦ ((m i - stepNStar s₁ s₂ k i : ℤ) : ℂ)) = fun i ↦ (k i : ℂ) :=
      funext fun i ↦ by have := congrFun hmn i; simp only [Pi.sub_apply] at this; rw [this]
    rw [← Finset.add_sum_erase _ _ (stepNStar_mem_trigBox s₁ s₂ k), hk_fun, hmn]; exact hmain
  exact ⟨u, ⟨hu_eq, hcols, hrows⟩, fun v ⟨hv_eq, hv_cols, hv_rows⟩ ↦
    prop4_repaired_unique hP hv_eq hu_eq
      (fun p hp0 hps ↦ (hv_cols p hp0 hps).trans (hcols p hp0 hps).symm)
      (fun q hq0 hqs ↦ (hv_rows q hq0 hqs).trans (hrows q hq0 hqs).symm)⟩

/-- In the small-degree regime `s₁ ≤ 1` and `s₂ ≤ 1`, `s₁ + 1` columns and `s₂ + 1` rows do
uniquely determine every solution of `genTrigOp s₁ s₂ P u = 0` under `HasNoIntRoot`. -/
theorem prop4_small_degree_true {s₁ s₂ : ℕ} (hs₁ : s₁ ≤ 1) (hs₂ : s₂ ≤ 1)
    {P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ} (hP : HasNoIntRoot P s₁ s₂)
    {u v : FormalSeries} (hu : genTrigOp s₁ s₂ P u = 0) (hv : genTrigOp s₁ s₂ P v = 0)
    (hcols : ∀ p : ℤ, 0 ≤ p → p ≤ (s₁ : ℤ) → x1Slice u p = x1Slice v p)
    (hrows : ∀ q : ℤ, 0 ≤ q → q ≤ (s₂ : ℤ) → x2Slice u q = x2Slice v q) : u = v :=
  prop4_repaired_unique hP hu hv
    (fun p hp0 hps ↦ hcols p hp0 (by omega)) (fun q hq0 hqs ↦ hrows q hq0 (by omega))

/-- Concrete non-constant differential-trigonometric operator witness for
`prop4_repaired_existsUnique` using `s₁ = 2`, `s₂ = 1`, and `P n = X₀² + 1`. -/
theorem prop4_nonconstant_operator_witness :
    let P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ := fun _ ↦ MvPolynomial.X 0 ^ 2 + 1
    HasNoIntRoot P 2 1 ∧
      ∃! u : FormalSeries, genTrigOp 2 1 P u = 0 ∧
        (∀ p : ℤ, 0 ≤ p → p < 4 → x1Slice u p = fun q ↦ if q = 0 then 1 else 0) ∧
        (∀ q : ℤ, 0 ≤ q → q < 2 →
          x2Slice u q = fun p ↦ if q = 0 ∧ 0 ≤ p ∧ p < 4 then 1 else 0) := by
  let P : (Fin 2 → ℤ) → MvPolynomial (Fin 2) ℂ := fun _ ↦ MvPolynomial.X 0 ^ 2 + 1
  have hP : HasNoIntRoot P 2 1 := fun _ _ m hzero ↦ by
    simp only [P, map_add, map_pow, MvPolynomial.eval_X, map_one] at hzero
    have hre := congrArg Complex.re hzero; norm_cast at hre; nlinarith [sq_nonneg (m 0)]
  refine ⟨hP, prop4_repaired_existsUnique hP (fun _ q ↦ if q = 0 then 1 else 0)
    (fun q p ↦ if q = 0 ∧ 0 ≤ p ∧ p < 4 then 1 else 0) fun p q hp0 hp4 _ _ ↦ by
      by_cases hqz : q = 0 <;> simp [hqz, hp0, show p < 4 by omega]⟩

end GeneralOperators

end Papers.arxiv_2407_01632

end
