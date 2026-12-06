module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Bläser, Julian Dörfler, Gorav
   Jindal, "PosSLP and Sum of Squares", arXiv:2403.00115v1, https://arxiv.org/abs/2403.00115v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Int.Basic

import CslibFrontier.Foundations.Algebra.Polynomial.RealRoot.RootBound
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact

/-!
# Positive Real Polynomials and Minimum Value Lower Bounds (Appendix A & §4.1)

Formalization of the analytic polynomial results of *PosSLP and Sum of Squares*
(`arXiv:2403.00115`):

- `real_pos_poly_eq_sq_add_sq` (`lem:realpossumoftwosqr`, Appendix A): every nonnegative real
  polynomial `f ∈ ℝ[X]` is a sum of two squares `f = g ^ 2 + h ^ 2` with `g, h ∈ ℝ[X]`.
- `minValPosPoly_counterexample_deg_zero`: explicit counterexample showing that the strict
  inequality of `thm:minpolyfval` and `lem:minvalpospoly` requires `deg f ≥ 1` (for `f = 1`,
  `d = 0`, `τ = 1`, `m = 1` whereas the RHS equals `2`).
- `minVal_posPoly_on_Icc` (`thm:minpolyfval`, Basu–Leroy–Roy 2009 Thm 1.2): lower bound on
  the minimum of a strictly positive integer polynomial of degree `d ≥ 1` on `[0, 1]`, proved
  directly via the Sylvester resultant of `f(X) - Y` and `f'(X)` and Hadamard's inequality.
- `minVal_posPoly_on_univ` (`lem:minvalpospoly`): extension of the lower bound to all of `ℝ`.
-/

public section

namespace Papers.arxiv_2403_00115

open Polynomial Matrix

/-! ### Appendix A: Positive Real Polynomials as Sums of Two Squares (`lem:realpossumoftwosqr`) -/

/-- If `f ∈ ℝ[X]` satisfies `f(x) ≥ 0` for all `x ∈ ℝ` and `f(r) = 0`, then `f'(r) = 0`. -/
private theorem derivative_eval_eq_zero_of_nonneg_of_eval_eq_zero {f : ℝ[X]}
    (hnn : ∀ x : ℝ, 0 ≤ f.eval x) {r : ℝ} (hr : f.eval r = 0) :
    f.derivative.eval r = 0 := by
  have hmin : IsLocalMin (fun x => f.eval x) r := by
    refine Filter.Eventually.of_forall fun x => ?_
    change f.eval r ≤ f.eval x
    rw [hr]; exact hnn x
  have hderiv : HasDerivAt (fun x => f.eval x) (f.derivative.eval r) r := f.hasDerivAt r
  exact hderiv.deriv ▸ hmin.deriv_eq_zero

/-- If `f(r) = 0` and `f'(r) = 0` in `ℝ[X]`, then `(X - C r) ^ 2 ∣ f`. -/
private theorem sq_sub_C_dvd_of_eval_and_deriv_eq_zero {f : ℝ[X]} {r : ℝ}
    (h0 : f.eval r = 0) (h1 : f.derivative.eval r = 0) :
    (X - C r) ^ 2 ∣ f := by
  have hd1 : X - C r ∣ f := dvd_iff_isRoot.mpr h0
  obtain ⟨q, hq⟩ := hd1
  have hderiv : f.derivative = q + (X - C r) * q.derivative := by
    rw [hq, derivative_mul, derivative_sub, derivative_X, derivative_C, sub_zero, one_mul]
  have hq0 : q.eval r = 0 := by
    have := congrArg (eval r) hderiv
    simp only [h1, eval_add, eval_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul,
      add_zero] at this
    exact this.symm
  obtain ⟨q', hq'⟩ := dvd_iff_isRoot.mpr hq0
  exact ⟨q', by rw [hq, hq', sq]; ring⟩

/-- **Lemma (`lem:realpossumoftwosqr`, Appendix A)**: Every nonnegative univariate real polynomial
`f ∈ ℝ[X]` can be written as a sum of two squares `f = g ^ 2 + h ^ 2` with `g, h ∈ ℝ[X]`. -/
theorem real_pos_poly_eq_sq_add_sq (f : ℝ[X]) (hf : ∀ x : ℝ, 0 ≤ f.eval x) :
    ∃ g h : ℝ[X], f = g ^ 2 + h ^ 2 := by
  -- Strong induction on `f.natDegree`.
  suffices hmain : ∀ n : ℕ, ∀ f : ℝ[X], f.natDegree ≤ n → (∀ x : ℝ, 0 ≤ f.eval x) →
      ∃ g h : ℝ[X], f = g ^ 2 + h ^ 2 from hmain f.natDegree f le_rfl hf
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro f hdeg hnn
    by_cases hf0 : f = 0
    · exact ⟨0, 0, by simp [hf0]⟩
    · by_cases hd0 : f.natDegree = 0
      · have hconst : f = C (f.eval 0) := by
          rw [eq_C_of_natDegree_eq_zero hd0, eval_C]
        refine ⟨C (Real.sqrt (f.eval 0)), 0, ?_⟩
        conv_lhs => rw [hconst]
        rw [zero_pow (by norm_num), add_zero, ← C_pow, Real.sq_sqrt (hnn 0)]
      · -- `f.natDegree ≥ 1`: find a complex root `z : ℂ` of `f.map (algebraMap ℝ ℂ)`.
        let fC : ℂ[X] := f.map (algebraMap ℝ ℂ)
        have hdegC : fC.natDegree = f.natDegree :=
          natDegree_map_eq_of_injective Complex.ofReal_injective f
        have hdeg_pos : 0 < fC.degree := by
          rw [degree_eq_natDegree (by
            intro h0
            exact hf0 ((Polynomial.map_eq_zero_iff (f := algebraMap ℝ ℂ)
              Complex.ofReal_injective).mp h0)), hdegC]
          exact_mod_cast Nat.pos_of_ne_zero hd0
        obtain ⟨z, hz⟩ := IsAlgClosed.exists_root fC (ne_of_gt hdeg_pos)
        by_cases him : z.im = 0
        · -- Case 1: real root `r = z.re`.
          let r : ℝ := z.re
          have hz_eq : z = (r : ℂ) := Complex.ext rfl (by simp [him])
          have hr0 : f.eval r = 0 := by
            have h1 : (algebraMap ℝ ℂ) (f.eval r) = 0 := by
              have hm := Polynomial.eval_map_apply (f := algebraMap ℝ ℂ) (p := f) (x := r)
              change fC.eval (r : ℂ) = (algebraMap ℝ ℂ) (f.eval r) at hm
              rw [← hm, ← hz_eq]
              exact hz
            exact Complex.ofReal_eq_zero.mp h1
          have hr1 : f.derivative.eval r = 0 :=
            derivative_eval_eq_zero_of_nonneg_of_eval_eq_zero hnn hr0
          obtain ⟨q, hq⟩ := sq_sub_C_dvd_of_eval_and_deriv_eq_zero hr0 hr1
          have hq_nn : ∀ x : ℝ, 0 ≤ q.eval x := by
            intro x
            by_cases hxr : x = r
            · -- Continuity of `q.eval` at `r` from `q(r + ε/2) ≥ 0`.
              rw [hxr]
              by_contra hneg
              push Not at hneg
              have hcont : ContinuousAt (fun y => q.eval y) r := q.continuous.continuousAt
              have hev : ∀ᶠ y in nhds r, q.eval y < 0 :=
                hcont.eventually (gt_mem_nhds hneg)
              rw [Metric.eventually_nhds_iff] at hev
              obtain ⟨ε, hε, hball⟩ := hev
              have hlt : q.eval (r + ε / 2) < 0 := hball (by
                rw [Real.dist_eq]; simp only [add_sub_cancel_left]
                rw [abs_of_pos (by linarith)]; linarith)
              have hpos : 0 < ((r + ε / 2) - r) ^ 2 := by
                rw [add_sub_cancel_left]; positivity
              have hfval := hnn (r + ε / 2)
              rw [hq, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hfval
              nlinarith
            · have hpos : 0 < (x - r) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hxr)
              have hfval := hnn x
              rw [hq, eval_mul, eval_pow, eval_sub, eval_X, eval_C] at hfval
              nlinarith
          have hq_ne : q ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hq; exact hf0 hq
          have hq_deg : q.natDegree < n := by
            have hlin : ((X - C r : ℝ[X]) ^ 2).natDegree = 2 := by
              rw [natDegree_pow, natDegree_X_sub_C]
            have hne2 : (X - C r : ℝ[X]) ^ 2 ≠ 0 := pow_ne_zero 2 (X_sub_C_ne_zero r)
            have hmul := natDegree_mul hne2 hq_ne
            rw [← hq, hlin] at hmul
            omega
          obtain ⟨g₁, h₁, hq_eq⟩ := ih q.natDegree hq_deg q le_rfl hq_nn
          refine ⟨(X - C r) * g₁, (X - C r) * h₁, ?_⟩
          rw [hq, hq_eq]; ring
        · -- Case 2: non-real root `z = s + i t` with `t ≠ 0`.
          let s : ℝ := z.re
          let t : ℝ := z.im
          let p : ℝ[X] := (X - C s) ^ 2 + C (t ^ 2)
          have hp_monic : p.Monic := by
            have h1 : ((X - C s) ^ 2).Monic := (monic_X_sub_C s).pow 2
            have h2 : (C (t ^ 2) : ℝ[X]).degree < ((X - C s) ^ 2).degree := by
              rw [degree_eq_natDegree (pow_ne_zero 2 (X_sub_C_ne_zero s)),
                natDegree_pow, natDegree_X_sub_C]
              exact (degree_C_le).trans_lt (by norm_num)
            exact h1.add_of_left h2
          have hp_map : p.map (algebraMap ℝ ℂ) = (X - C z) * (X - C (star z)) := by
            have hz_re : z + star z = 2 * (s : ℂ) := by
              apply Complex.ext <;> simp [s]; ring
            have hz_mul : z * star z = ((s ^ 2 + t ^ 2 : ℝ) : ℂ) := by
              apply Complex.ext <;> simp [s, t, sq]; ring
            have hC1 : C z + C (star z) = 2 * C (s : ℂ) := by
              rw [← map_add, hz_re, map_mul, map_ofNat]
            have hC2 : C z * C (star z) = C (s : ℂ) ^ 2 + C (t : ℂ) ^ 2 := by
              rw [← map_mul, hz_mul]
              push_cast
              simp [map_add, map_pow]
            have hpoly : (X - C (s : ℂ)) ^ 2 + C ((t ^ 2 : ℝ) : ℂ) =
                (X - C z) * (X - C (star z)) := by
              rw [Complex.ofReal_pow, map_pow]
              linear_combination X * hC1 - hC2
            simp only [p, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_sub,
              Polynomial.map_X, Polynomial.map_C]
            exact hpoly
          have hconj : fC.IsRoot (star z) := by
            have h1 : fC.eval (star z) = star (fC.eval z) := by
              simpa only [fC, ← Polynomial.eval₂_eq_eval_map, ← Polynomial.aeval_def,
                Complex.star_def] using Polynomial.aeval_conj f z
            rw [IsRoot, h1, hz, star_zero]
          have hne_conj : z ≠ star z := by
            intro h
            have := congrArg Complex.im h
            simp only [Complex.star_def, Complex.conj_im] at this
            exact him (by linarith)
          have hdvdC : p.map (algebraMap ℝ ℂ) ∣ fC := by
            rw [hp_map]
            have h1 : X - C z ∣ fC := dvd_iff_isRoot.mpr hz
            have h2 : X - C (star z) ∣ fC := dvd_iff_isRoot.mpr hconj
            have hcop : IsCoprime (X - C z) (X - C (star z)) :=
              isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr hne_conj))
            exact hcop.mul_dvd h1 h2
          -- Pull divisibility back from `ℂ[X]` to `ℝ[X]` using `modByMonic`.
          have hdvdR : p ∣ f := by
            rw [← Polynomial.modByMonic_eq_zero_iff_dvd hp_monic]
            apply (Polynomial.map_eq_zero_iff (f := algebraMap ℝ ℂ) Complex.ofReal_injective).mp
            rw [Polynomial.map_modByMonic (algebraMap ℝ ℂ) hp_monic]
            exact (Polynomial.modByMonic_eq_zero_iff_dvd (hp_monic.map (algebraMap ℝ ℂ))).mpr hdvdC
          obtain ⟨q, hq⟩ := hdvdR
          have hq_nn : ∀ x : ℝ, 0 ≤ q.eval x := by
            intro x
            have hp_pos : 0 < p.eval x := by
              simp only [p, eval_add, eval_pow, eval_sub, eval_X, eval_C]
              have ht2 : 0 < t ^ 2 := sq_pos_of_ne_zero him
              nlinarith [sq_nonneg (x - s)]
            have hfval := hnn x
            rw [hq, eval_mul] at hfval
            nlinarith
          have hq_ne : q ≠ 0 := by
            intro h0; rw [h0, mul_zero] at hq; exact hf0 hq
          have hp_deg : p.natDegree = 2 := by
            have h1 : ((X - C s) ^ 2).natDegree = 2 := by
              rw [natDegree_pow, natDegree_X_sub_C]
            have h2 : (C (t ^ 2) : ℝ[X]).natDegree < ((X - C s) ^ 2).natDegree := by
              rw [natDegree_C, h1]; norm_num
            rw [natDegree_add_eq_left_of_natDegree_lt h2, h1]
          have hq_deg : q.natDegree < n := by
            have hmul := natDegree_mul hp_monic.ne_zero hq_ne
            rw [← hq, hp_deg] at hmul
            omega
          obtain ⟨g₁, h₁, hq_eq⟩ := ih q.natDegree hq_deg q le_rfl hq_nn
          refine ⟨(X - C s) * g₁ - C t * h₁, (X - C s) * h₁ + C t * g₁, ?_⟩
          rw [hq, hq_eq]
          simp only [p, map_pow]
          ring

/-! ### Degree-Zero Counterexample for `thm:minpolyfval` / `lem:minvalpospoly` -/

/-- **Counterexample (`d = 0`)**: For the constant positive integer polynomial `f = 1`
(degree `d = 0`, bit-size bound `τ = 1`), the global minimum is `m = 1`, whereas the literal
right-hand side `3^(d/2) / (2^((2d - 1)τ) * (d + 1)^(2d - 1/2))` evaluates to `2 > 1`.
Hence `thm:minpolyfval` and `lem:minvalpospoly` require `1 ≤ f.natDegree`. -/
theorem minValPosPoly_counterexample_deg_zero :
    let f : ℤ[X] := 1
    let d : ℕ := f.natDegree
    let τ : ℕ := 1
    (∀ x : ℝ, (1 : ℝ) ≤ aeval x f) ∧
    (∀ i, |(f.coeff i : ℤ)| < (2 : ℤ) ^ τ) ∧
    ¬ ((1 : ℝ) > (3 : ℝ) ^ ((d : ℝ) / 2) /
      ((2 : ℝ) ^ ((2 * (d : ℝ) - 1) * (τ : ℝ)) * ((d : ℝ) + 1) ^ (2 * (d : ℝ) - 1 / 2))) := by
  refine ⟨fun x => by simp, fun i => ?_, ?_⟩
  · cases i with
    | zero => simp
    | succ n => simp [Polynomial.coeff_one]
  · norm_num [Real.rpow_neg_one]

/-! ### Basu–Leroy–Roy (2009) Minimum Value Lower Bound via Sylvester Resultant -/

/-- The `(2d - 1) × (2d - 1)` Sylvester matrix of `f(X) - Y` and `f'(X)` over `ℤ[Y]`,
where `Y = Polynomial.X` is the value indeterminate.
Rows `0 .. d - 2` are shifts of `f(X) - Y` and rows `d - 1 .. 2d - 2` are shifts of `f'(X)`. -/
private noncomputable def critSylvesterMat (f : ℤ[X]) (d : ℕ) :
    Matrix (Fin (2 * d - 1)) (Fin (2 * d - 1)) (ℤ[X]) :=
  fun i j =>
    if i.1 < d - 1 then
      if j.1 = i.1 then C (f.coeff 0) - X
      else if i.1 < j.1 ∧ j.1 ≤ i.1 + d then C (f.coeff (j.1 - i.1))
      else 0
    else
      let r := i.1 - (d - 1)
      if r ≤ j.1 ∧ j.1 ≤ r + (d - 1) then C (f.derivative.coeff (j.1 - r))
      else 0

/-- Constant-row version of `critSylvesterMat` with a boolean mask `mask : Fin (d - 1) → Bool`:
for `i < d - 1`, if `mask i = true` then row `i` is the standard basis vector `e_i`;
if `mask i = false` then row `i` is the `i`-th shift of `f`. -/
private noncomputable def critSylvesterSlice (f : ℤ[X]) (d : ℕ)
    (mask : Fin (d - 1) → Bool) : Matrix (Fin (2 * d - 1)) (Fin (2 * d - 1)) ℤ :=
  fun i j =>
    if hi : i.1 < d - 1 then
      if mask ⟨i.1, hi⟩ then
        if j.1 = i.1 then 1 else 0
      else
        if i.1 ≤ j.1 ∧ j.1 ≤ i.1 + d then f.coeff (j.1 - i.1) else 0
    else
      let r := i.1 - (d - 1)
      if r ≤ j.1 ∧ j.1 ≤ r + (d - 1) then f.derivative.coeff (j.1 - r) else 0

/-- Partially expanded critical Sylvester matrix with the first `k` rows already split by `mask`. -/
private noncomputable def critSylvesterPartial (f : ℤ[X]) (d k : ℕ) (mask : Fin k → Bool) :
    Matrix (Fin (2 * d - 1)) (Fin (2 * d - 1)) ℤ[X] :=
  Matrix.of fun i j =>
    if hi : i.1 < k then
      if mask ⟨i.1, hi⟩ then (if j.1 = i.1 then 1 else 0)
      else (if i.1 ≤ j.1 ∧ j.1 ≤ i.1 + d then C (f.coeff (j.1 - i.1)) else 0)
    else critSylvesterMat f d i j

private theorem coeff_C_mul_neg_X_pow (c : ℤ) (m j : ℕ) :
    (C c * (-X : ℤ[X]) ^ m).coeff j = if m = j then c * (-1) ^ m else 0 := by
  have h1 : (-X : ℤ[X]) ^ m = C ((-1 : ℤ) ^ m) * X ^ m := by
    rw [neg_eq_neg_one_mul, mul_pow]
    simp [map_pow]
  rw [h1, ← mul_assoc, ← C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs <;> omega

/-- Multilinear expansion of `det (critSylvesterMat f d)` into a sum over masks on the first
`d - 1` rows. -/
private theorem det_critSylvesterMat_eq_sum (f : ℤ[X]) (d : ℕ) (hd : 1 ≤ d) :
    (critSylvesterMat f d).det =
      ∑ mask : Fin (d - 1) → Bool,
        C ((critSylvesterSlice f d mask).det) *
          (-X) ^ (Finset.univ.filter fun k : Fin (d - 1) => mask k = true).card := by
  have hexp : ∀ k (hk : k ≤ d - 1),
      (critSylvesterMat f d).det =
        ∑ mask : Fin k → Bool,
          (critSylvesterPartial f d k mask).det *
            (-X) ^ (Finset.univ.filter fun u : Fin k => mask u = true).card := by
    intro k
    induction k with
    | zero =>
      intro _
      rw [Fintype.sum_unique]
      have hcard0 : ∀ m : Fin 0 → Bool,
          (Finset.univ.filter fun u : Fin 0 => m u = true).card = 0 := fun _ => by simp
      rw [hcard0, pow_zero, mul_one]
      congr 1
    | succ k ih =>
      intro hk
      rw [ih (by omega)]
      let r₀ : Fin (2 * d - 1) := ⟨k, by omega⟩
      have hsplit : ∀ mask : Fin k → Bool,
          (critSylvesterPartial f d k mask).det =
            (critSylvesterPartial f d (k + 1) (Fin.snoc (α := fun _ => Bool) mask false)).det +
            (critSylvesterPartial f d (k + 1) (Fin.snoc (α := fun _ => Bool) mask true)).det *
              (-X) := by
        intro mask
        set M := critSylvesterPartial f d k mask
        let v₀ : Fin (2 * d - 1) → ℤ[X] := fun j =>
          if k ≤ j.1 ∧ j.1 ≤ k + d then C (f.coeff (j.1 - k)) else 0
        let v₁ : Fin (2 * d - 1) → ℤ[X] := fun j => if j.1 = k then 1 else 0
        have hrow : M r₀ = v₀ + (-X : ℤ[X]) • v₁ := by
          ext j
          simp only [M, critSylvesterPartial, r₀, v₀, v₁, Matrix.of_apply, lt_self_iff_false,
            ↓reduceDIte, critSylvesterMat, show k < d - 1 by omega, ↓reduceIte, Pi.add_apply,
            Pi.smul_apply, smul_eq_mul]
          by_cases hjk : j.1 = k
          · simp [hjk, sub_eq_add_neg]
          · simp only [hjk, ↓reduceIte, mul_zero, add_zero]
            by_cases hgt : k < j.1 ∧ j.1 ≤ k + d
            · simp only [hgt, ↓reduceIte, hgt.1.le, and_self]
            · simp only [hgt, ↓reduceIte]
              have hnot : ¬ (k ≤ j.1 ∧ j.1 ≤ k + d) := by omega
              simp only [hnot, ↓reduceIte]
        have hM_upd : M = M.updateRow r₀ (v₀ + (-X : ℤ[X]) • v₁) := by
          rw [← hrow, Matrix.updateRow_eq_self]
        rw [hM_upd, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, mul_comm (-X)]
        congr 1
        · congr 1; ext i j
          by_cases hir : i = r₀
          · subst hir
            simp only [M, critSylvesterPartial, r₀, v₀, Matrix.updateRow_self, Matrix.of_apply,
              Nat.lt_succ_self, ↓reduceDIte]
            have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
            rw [hlast, Fin.snoc_last]
            simp
          · have hine : i.1 ≠ k := fun h => hir (Fin.ext h)
            simp only [Matrix.updateRow_ne hir, M, critSylvesterPartial, Matrix.of_apply]
            by_cases hik : i.1 < k
            · have hik1 : i.1 < k + 1 := by omega
              simp only [hik, hik1, ↓reduceDIte]
              have hsn :
                  Fin.snoc (α := fun _ => Bool) mask false ⟨i.1, hik1⟩ = mask ⟨i.1, hik⟩ := by
                simp [Fin.snoc, hik]
              rw [hsn]
            · have hnot1 : ¬ i.1 < k + 1 := by omega
              simp only [hik, hnot1, ↓reduceDIte]
        · congr 2; ext i j
          by_cases hir : i = r₀
          · subst hir
            simp only [M, critSylvesterPartial, r₀, v₁, Matrix.updateRow_self, Matrix.of_apply,
              Nat.lt_succ_self, ↓reduceDIte]
            have hlast : (⟨k, Nat.lt_succ_self k⟩ : Fin (k + 1)) = Fin.last k := rfl
            rw [hlast, Fin.snoc_last]
            simp
          · have hine : i.1 ≠ k := fun h => hir (Fin.ext h)
            simp only [Matrix.updateRow_ne hir, M, critSylvesterPartial, Matrix.of_apply]
            by_cases hik : i.1 < k
            · have hik1 : i.1 < k + 1 := by omega
              simp only [hik, hik1, ↓reduceDIte]
              have hsn : Fin.snoc (α := fun _ => Bool) mask true ⟨i.1, hik1⟩ = mask ⟨i.1, hik⟩ := by
                simp [Fin.snoc, hik]
              rw [hsn]
            · have hnot1 : ¬ i.1 < k + 1 := by omega
              simp only [hik, hnot1, ↓reduceDIte]
      simp_rw [hsplit, add_mul]
      rw [Finset.sum_add_distrib]
      symm
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun m : Fin (k + 1) → Bool => m (Fin.last k) = false)]
      congr 1
      · refine Finset.sum_bij (fun m _ => Fin.init m) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro m₁ hm₁ m₂ hm₂ hinit
          rw [Finset.mem_filter] at hm₁ hm₂
          ext i
          refine Fin.lastCases ?_ (fun j => congrFun hinit j) i
          rw [hm₁.2, hm₂.2]
        · intro mask _
          refine ⟨Fin.snoc (α := fun _ => Bool) mask false,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.snoc_last _ _⟩,
            Fin.init_snoc _ _⟩
        · intro m hm
          rw [Finset.mem_filter] at hm
          have hsn : Fin.snoc (α := fun _ => Bool) (Fin.init m) false = m := by
            conv_rhs => rw [← Fin.snoc_init_self m, hm.2]
          have hcard : (Finset.univ.filter fun u : Fin (k + 1) => m u = true).card =
              (Finset.univ.filter fun u : Fin k => Fin.init m u = true).card := by
            refine Finset.card_bij (fun u hu => ⟨u.1, by
              have hu' := (Finset.mem_filter.mp hu).2
              have hne : u ≠ Fin.last k := by
                intro heq; subst heq; rw [hm.2] at hu'; exact Bool.false_ne_true hu'
              have := u.2; have : u.1 ≠ k := fun h => hne (Fin.ext h); omega⟩) ?_ ?_ ?_
            · intro u hu
              rw [Finset.mem_filter] at hu ⊢
              exact ⟨Finset.mem_univ _, by simpa [Fin.init] using hu.2⟩
            · intro u₁ _ u₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
            · intro j hj
              rw [Finset.mem_filter] at hj
              exact ⟨j.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by simpa [Fin.init] using hj.2⟩, rfl⟩
          rw [hsn, hcard]
      · refine Finset.sum_bij (fun m _ => Fin.init m) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro m₁ hm₁ m₂ hm₂ hinit
          rw [Finset.mem_filter] at hm₁ hm₂
          have h1 : m₁ (Fin.last k) = true := Bool.eq_true_of_not_eq_false hm₁.2
          have h2 : m₂ (Fin.last k) = true := Bool.eq_true_of_not_eq_false hm₂.2
          ext i
          refine Fin.lastCases ?_ (fun j => congrFun hinit j) i
          rw [h1, h2]
        · intro mask _
          refine ⟨Fin.snoc (α := fun _ => Bool) mask true,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩,
            Fin.init_snoc _ _⟩
        · intro m hm
          rw [Finset.mem_filter] at hm
          have htrue : m (Fin.last k) = true := Bool.eq_true_of_not_eq_false hm.2
          have hsn : Fin.snoc (α := fun _ => Bool) (Fin.init m) true = m := by
            conv_rhs => rw [← Fin.snoc_init_self m, htrue]
          have hcard : (Finset.univ.filter fun u : Fin (k + 1) => m u = true).card =
              (Finset.univ.filter fun u : Fin k => Fin.init m u = true).card + 1 := by
            have hmem : Fin.last k ∈ Finset.univ.filter fun u : Fin (k + 1) => m u = true :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, htrue⟩
            rw [← Finset.card_erase_add_one hmem]
            congr 1
            refine Finset.card_bij (fun u hu => ⟨u.1, by
              have hne : u ≠ Fin.last k := (Finset.mem_erase.mp hu).1
              have := u.2; have : u.1 ≠ k := fun h => hne (Fin.ext h); omega⟩) ?_ ?_ ?_
            · intro u hu
              rw [Finset.mem_erase, Finset.mem_filter] at hu
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Fin.init] using hu.2.2⟩
            · intro u₁ _ u₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
            · intro j hj
              rw [Finset.mem_filter] at hj
              exact ⟨j.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j,
                Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [Fin.init] using hj.2⟩⟩, rfl⟩
          rw [hsn, hcard, pow_succ, mul_assoc, mul_comm (-X)]
  rw [hexp (d - 1) le_rfl]
  refine Finset.sum_congr rfl fun mask _ => ?_
  congr 1
  have hmap : critSylvesterPartial f d (d - 1) mask =
      (critSylvesterSlice f d mask).map Polynomial.C := by
    ext i j
    simp only [critSylvesterPartial, Matrix.of_apply, Matrix.map_apply, critSylvesterSlice,
      critSylvesterMat]
    split_ifs <;> simp
  rw [hmap]
  exact (RingHom.map_det Polynomial.C (critSylvesterSlice f d mask)).symm

/-- `det (critSylvesterMat f d)` is nonzero whenever `f.natDegree = d` and `1 ≤ d`:
its `(d - 1)`-th coefficient is `(-1)^(d - 1) * (d * f.leadingCoeff) ^ d ≠ 0`. -/
private theorem det_critSylvesterMat_ne_zero {f : ℤ[X]} {d : ℕ} (hd : 1 ≤ d)
    (hdeg : f.natDegree = d) : (critSylvesterMat f d).det ≠ 0 := by
  intro hzero
  have hcoeff := congrArg (fun p : ℤ[X] => p.coeff (d - 1)) hzero
  rw [det_critSylvesterMat_eq_sum f d hd, ← Polynomial.lcoeff_apply, map_sum,
    Polynomial.coeff_zero] at hcoeff
  simp only [Polynomial.lcoeff_apply] at hcoeff
  -- Only `mask = fun _ => true` has cardinality `d - 1`; all other masks have card `< d - 1`.
  have honly : ∀ mask : Fin (d - 1) → Bool, mask ≠ (fun _ => true) →
      (C (critSylvesterSlice f d mask).det *
        (-X) ^ (Finset.univ.filter fun k : Fin (d - 1) => mask k = true).card).coeff
        (d - 1) = 0 := by
    intro mask hne
    have hlt : (Finset.univ.filter fun k : Fin (d - 1) => mask k = true).card < d - 1 := by
      have hex : ∃ k : Fin (d - 1), mask k = false := by
        by_contra hall; push Not at hall
        apply hne; funext k; cases h : mask k <;> simp_all
      obtain ⟨k₀, hk₀⟩ := hex
      have hss : (Finset.univ.filter fun k : Fin (d - 1) => mask k = true) ⊂ Finset.univ := by
        rw [Finset.ssubset_iff_subset_ne]
        refine ⟨Finset.filter_subset _ _, fun heq => ?_⟩
        have : k₀ ∈ Finset.univ.filter fun k : Fin (d - 1) => mask k = true := by
          rw [heq]; exact Finset.mem_univ _
        rw [Finset.mem_filter] at this; simp [hk₀] at this
      simpa using Finset.card_lt_card hss
    rw [coeff_C_mul_neg_X_pow, ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
  rw [Finset.sum_eq_single (fun _ : Fin (d - 1) => true)
    (fun mask _ hne => honly mask hne) (fun h => absurd (Finset.mem_univ _) h)] at hcoeff
  have hcard_all : (Finset.univ.filter fun _ : Fin (d - 1) => true = true).card = d - 1 := by simp
  rw [hcard_all, coeff_C_mul_neg_X_pow, ite_eq_left_iff.mpr (fun h => absurd rfl h)] at hcoeff
  -- `critSylvesterSlice f d (fun _ => true)` is lower triangular!
  have hlow : (critSylvesterSlice f d (fun _ => true)).IsLowerTriangular := by
    intro i j hij
    change i.1 < j.1 at hij
    simp only [critSylvesterSlice]
    split_ifs with hi hjeq hr
    · omega
    · rfl
    · omega
    · rfl
  have hdet_tri := Matrix.det_of_isLowerTriangular _ hlow
  rw [hdet_tri] at hcoeff
  have hprod_ne : (∏ i : Fin (2 * d - 1), critSylvesterSlice f d (fun _ => true) i i) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    simp only [critSylvesterSlice]
    split_ifs with hi hr
    · norm_num
    · have hsub : i.1 - (i.1 - (d - 1)) = d - 1 := by omega
      rw [hsub, Polynomial.coeff_derivative, show d - 1 + 1 = d by omega, ← hdeg]
      have hfne : f ≠ 0 := by intro h0; subst h0; simp at hdeg; omega
      exact mul_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hfne)
        (by rw [hdeg]; omega : ((f.natDegree - 1 : ℕ) : ℤ) + 1 ≠ 0)
    · omega
  have hsign : (-1 : ℤ) ^ (d - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact mul_ne_zero hprod_ne hsign hcoeff

/-- At any critical point `x₀ : ℝ` (`f'(x₀) = 0`), `m = f(x₀)` is a root of
`det (critSylvesterMat f d)`. -/
private theorem aeval_det_critSylvesterMat_eq_zero {f : ℤ[X]} {d : ℕ} (hd : 1 ≤ d)
    (hdeg : f.natDegree ≤ d) {x₀ : ℝ} (hcrit : aeval x₀ f.derivative = 0) :
    aeval (aeval x₀ f) (critSylvesterMat f d).det = 0 := by
  let m : ℝ := aeval x₀ f
  let φ : ℤ[X] →+* ℝ := (aeval m).toRingHom
  rw [show aeval m (critSylvesterMat f d).det = φ (critSylvesterMat f d).det from rfl,
    RingHom.map_det]
  let M : Matrix (Fin (2 * d - 1)) (Fin (2 * d - 1)) ℝ := (critSylvesterMat f d).map φ
  let v : Fin (2 * d - 1) → ℝ := fun j => x₀ ^ j.1
  have hv_ne : v ≠ 0 := by
    intro h0
    have := congrFun h0 ⟨0, by omega⟩
    simp [v] at this
  have hMv : M *ᵥ v = 0 := by
    ext i
    simp only [M, Matrix.mulVec, dotProduct, Matrix.map_apply, Pi.zero_apply, v, critSylvesterMat]
    by_cases hi : i.1 < d - 1
    · simp only [hi, ↓reduceIte]
      have hsum : ∑ j : Fin (2 * d - 1),
          φ (if j.1 = i.1 then C (f.coeff 0) - X
            else if i.1 < j.1 ∧ j.1 ≤ i.1 + d then C (f.coeff (j.1 - i.1)) else 0) * x₀ ^ j.1 =
          x₀ ^ i.1 * (aeval x₀ f - m) := by
        have hrew : ∀ j : Fin (2 * d - 1),
            φ (if j.1 = i.1 then C (f.coeff 0) - X
              else if i.1 < j.1 ∧ j.1 ≤ i.1 + d then C (f.coeff (j.1 - i.1)) else 0) * x₀ ^ j.1 =
            (if i.1 ≤ j.1 ∧ j.1 ≤ i.1 + d then (f.coeff (j.1 - i.1) : ℝ) * x₀ ^ j.1 else 0) -
              (if j.1 = i.1 then m * x₀ ^ i.1 else 0) := by
          intro j
          by_cases hji : j.1 = i.1
          · simp only [hji, ↓reduceIte, le_refl, Nat.le_add_right, and_self, Nat.sub_self, map_sub,
              φ, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_X, map_intCast, eq_intCast]
            ring
          · simp only [hji, ↓reduceIte, sub_zero]
            by_cases hgt : i.1 < j.1 ∧ j.1 ≤ i.1 + d
            · simp only [hgt, ↓reduceIte, hgt.1.le, and_self]
              simp [φ]
            · have hnot : ¬ (i.1 ≤ j.1 ∧ j.1 ≤ i.1 + d) := by omega
              simp only [hgt, hnot, ↓reduceIte, map_zero, zero_mul]
        simp_rw [hrew, Finset.sum_sub_distrib]
        have h2 : ∑ j : Fin (2 * d - 1), (if j.1 = i.1 then m * x₀ ^ i.1 else 0) =
            m * x₀ ^ i.1 := by
          rw [Finset.sum_eq_single i]
          · simp
          · intro j _ hne; exact ite_eq_right_iff.mpr (fun h => absurd (Fin.ext h) hne)
          · intro h; exact absurd (Finset.mem_univ i) h
        have h1 : ∑ j : Fin (2 * d - 1),
            (if i.1 ≤ j.1 ∧ j.1 ≤ i.1 + d then (f.coeff (j.1 - i.1) : ℝ) * x₀ ^ j.1 else 0) =
            x₀ ^ i.1 * aeval x₀ f := by
          rw [← Finset.sum_filter]
          have haeval : aeval x₀ f = ∑ k ∈ Finset.range (d + 1), (f.coeff k : ℝ) * x₀ ^ k := by
            rw [aeval_eq_sum_range' (lt_of_le_of_lt hdeg (Nat.lt_succ_self d))]
            simp [Algebra.smul_def]
          rw [haeval, Finset.mul_sum]
          refine Finset.sum_bij (fun j _ => j.1 - i.1) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_filter] at hj; exact Finset.mem_range.mpr (by omega)
          · intro j₁ hj₁ j₂ hj₂ heq
            rw [Finset.mem_filter] at hj₁ hj₂; exact Fin.ext (by omega)
          · intro k hk
            rw [Finset.mem_range] at hk
            refine ⟨⟨i.1 + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              by dsimp only; omega, by dsimp only; omega⟩, by simp⟩
          · intro j hj
            rw [Finset.mem_filter] at hj
            have : x₀ ^ j.1 = x₀ ^ i.1 * x₀ ^ (j.1 - i.1) := by
              rw [← pow_add]; congr 1; omega
            rw [this]; ring
        rw [h1, h2]; ring
      rw [hsum, sub_self, mul_zero]
    · simp only [hi, ↓reduceIte]
      set r := i.1 - (d - 1)
      have hdeg' : f.derivative.natDegree ≤ d - 1 :=
        (natDegree_derivative_le f).trans (Nat.sub_le_sub_right hdeg 1)
      have hsum : ∑ j : Fin (2 * d - 1),
          φ (if r ≤ j.1 ∧ j.1 ≤ r + (d - 1) then C (f.derivative.coeff (j.1 - r)) else 0) *
            x₀ ^ j.1 = x₀ ^ r * aeval x₀ f.derivative := by
        have hrew : ∀ j : Fin (2 * d - 1),
            φ (if r ≤ j.1 ∧ j.1 ≤ r + (d - 1) then C (f.derivative.coeff (j.1 - r)) else 0) *
              x₀ ^ j.1 =
            if r ≤ j.1 ∧ j.1 ≤ r + (d - 1) then (f.derivative.coeff (j.1 - r) : ℝ) * x₀ ^ j.1
            else 0 := by
          intro j; split_ifs <;> simp [φ]
        simp_rw [hrew, ← Finset.sum_filter]
        have haeval : aeval x₀ f.derivative =
            ∑ k ∈ Finset.range d, (f.derivative.coeff k : ℝ) * x₀ ^ k := by
          rw [aeval_eq_sum_range' (by omega : f.derivative.natDegree < d)]
          simp [Algebra.smul_def]
        rw [haeval, Finset.mul_sum]
        refine Finset.sum_bij (fun j _ => j.1 - r) ?_ ?_ ?_ ?_
        · intro j hj; rw [Finset.mem_filter] at hj; exact Finset.mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ heq
          rw [Finset.mem_filter] at hj₁ hj₂; exact Fin.ext (by omega)
        · intro k hk
          rw [Finset.mem_range] at hk
          refine ⟨⟨r + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by dsimp only; omega, by dsimp only; omega⟩, by simp⟩
        · intro j hj
          rw [Finset.mem_filter] at hj
          have : x₀ ^ j.1 = x₀ ^ r * x₀ ^ (j.1 - r) := by
            rw [← pow_add]; congr 1; omega
          rw [this]; ring
      rw [hsum, hcrit, mul_zero]
  by_contra hdet_ne
  have hunit : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet_ne
  have h0 : v = 0 := by
    have := congrArg (M⁻¹ *ᵥ ·) hMv
    rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec,
      Matrix.mulVec_zero] at this
  exact hv_ne h0

/-- Sum of squares `∑ k ∈ range (d + 1), k ^ 2 < (d + 1) ^ 3 / 3` (in `ℝ`) for all `d ≥ 1`. -/
private theorem sum_sq_range_lt_cube_div_three (d : ℕ) :
    (∑ k ∈ Finset.range (d + 1), (k : ℝ) ^ 2) < ((d : ℝ) + 1) ^ 3 / 3 := by
  have h6 : 6 * (∑ k ∈ Finset.range (d + 1), (k : ℝ) ^ 2) =
      (d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      push_cast; ring
  have hlt : (d : ℝ) * ((d : ℝ) + 1) * (2 * (d : ℝ) + 1) < 2 * ((d : ℝ) + 1) ^ 3 := by
    nlinarith [Nat.cast_nonneg (α := ℝ) d]
  linarith

/-- Hadamard bound on each slice determinant `|(critSylvesterSlice f d mask).det|`. -/
private theorem abs_det_critSylvesterSlice_le (f : ℤ[X]) (d : ℕ) (hd : 1 ≤ d)
    (_hdeg : f.natDegree ≤ d) (mask : Fin (d - 1) → Bool) :
    let Nf : ℝ := Real.sqrt (∑ k ∈ Finset.range (d + 1), (f.coeff k : ℝ) ^ 2)
    let Nd : ℝ := Real.sqrt (∑ k ∈ Finset.range d, (f.derivative.coeff k : ℝ) ^ 2)
    let t := (Finset.univ.filter fun k : Fin (d - 1) => mask k = true).card
    |((critSylvesterSlice f d mask).det : ℝ)| ≤ Nd ^ d * Nf ^ (d - 1 - t) := by
  intro Nf Nd t
  let A : Matrix (Fin (2 * d - 1)) (Fin (2 * d - 1)) ℂ :=
    (critSylvesterSlice f d mask).map (Int.castRingHom ℂ)
  have hhad := Matrix.hadamard_det_sq_le A
  have hdetA : ‖A.det‖ = |((critSylvesterSlice f d mask).det : ℝ)| := by
    have : A.det = ((critSylvesterSlice f d mask).det : ℂ) := by
      exact (RingHom.map_det (Int.castRingHom ℂ) (critSylvesterSlice f d mask)).symm
    rw [this, Complex.norm_intCast]
  rw [hdetA] at hhad
  -- Bound each row's squared Euclidean norm.
  have hrow : ∀ i : Fin (2 * d - 1),
      ∑ j : Fin (2 * d - 1), ‖A i j‖ ^ 2 ≤
        if hi : i.1 < d - 1 then
          if mask ⟨i.1, hi⟩ then 1 else Nf ^ 2
        else Nd ^ 2 := by
    intro i
    simp only [A, Matrix.map_apply, critSylvesterSlice, Int.coe_castRingHom]
    by_cases hi : i.1 < d - 1
    · simp only [hi, ↓reduceDIte]
      by_cases hm : mask ⟨i.1, hi⟩ = true
      · simp only [hm, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hne; simp [show j.1 ≠ i.1 from fun h => hne (Fin.ext h)]
        · intro h; exact absurd (Finset.mem_univ i) h
      · simp only [hm, Bool.false_eq_true, ↓reduceIte]
        rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
        have hrew : ∀ j : Fin (2 * d - 1),
            ‖((if i.1 ≤ j.1 ∧ j.1 ≤ i.1 + d then f.coeff (j.1 - i.1) else 0 : ℤ) : ℂ)‖ ^ 2 =
            if i.1 ≤ j.1 ∧ j.1 ≤ i.1 + d then (f.coeff (j.1 - i.1) : ℝ) ^ 2 else 0 := by
          intro j; split_ifs <;> simp [Complex.norm_intCast, sq_abs]
        simp_rw [hrew]
        rw [← Finset.sum_filter]
        refine le_of_eq (Finset.sum_bij (fun j _ => j.1 - i.1) ?_ ?_ ?_ ?_)
        · intro j hj; rw [Finset.mem_filter] at hj; exact Finset.mem_range.mpr (by omega)
        · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_filter] at hj₁ hj₂; exact Fin.ext (by omega)
        · intro k hk
          rw [Finset.mem_range] at hk
          exact ⟨⟨i.1 + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by dsimp only; omega, by dsimp only; omega⟩, by simp⟩
        · intro _ _; rfl
    · simp only [hi, ↓reduceDIte]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      set r := i.1 - (d - 1)
      have hi2 : i.1 < 2 * d - 1 := i.2
      have hrew : ∀ j : Fin (2 * d - 1),
          ‖((if r ≤ j.1 ∧ j.1 ≤ r + (d - 1) then
              f.derivative.coeff (j.1 - r) else 0 : ℤ) : ℂ)‖ ^ 2 =
          if r ≤ j.1 ∧ j.1 ≤ r + (d - 1) then (f.derivative.coeff (j.1 - r) : ℝ) ^ 2 else 0 := by
        intro j; split_ifs <;> simp [Complex.norm_intCast, sq_abs]
      simp_rw [hrew]
      rw [← Finset.sum_filter]
      refine le_of_eq (Finset.sum_bij (fun j _ => j.1 - r) ?_ ?_ ?_ ?_)
      · intro j hj; rw [Finset.mem_filter] at hj; exact Finset.mem_range.mpr (by omega)
      · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_filter] at hj₁ hj₂; exact Fin.ext (by omega)
      · intro k hk
        rw [Finset.mem_range] at hk
        exact ⟨⟨r + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          by dsimp only; omega, by dsimp only; omega⟩, by simp⟩
      · intro _ _; rfl
  have hprod_le : (∏ i : Fin (2 * d - 1), ∑ j : Fin (2 * d - 1), ‖A i j‖ ^ 2) ≤
      (Nd ^ d * Nf ^ (d - 1 - t)) ^ 2 := by
    have h1 : (∏ i : Fin (2 * d - 1), ∑ j : Fin (2 * d - 1), ‖A i j‖ ^ 2) ≤
        ∏ i : Fin (2 * d - 1),
          if hi : i.1 < d - 1 then if mask ⟨i.1, hi⟩ then (1 : ℝ) else Nf ^ 2 else Nd ^ 2 :=
      Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (fun i _ => hrow i)
    refine h1.trans_eq ?_
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ
      (fun i : Fin (2 * d - 1) => i.1 < d - 1)]
    have hbot : (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * d - 1) => ¬ i.1 < d - 1),
        if hi : i.1 < d - 1 then if mask ⟨i.1, hi⟩ then (1 : ℝ) else Nf ^ 2 else Nd ^ 2) =
        (Nd ^ 2) ^ d := by
      have hcard : (Finset.univ.filter (fun i : Fin (2 * d - 1) => ¬ i.1 < d - 1)).card = d := by
        conv_rhs => rw [← Fintype.card_fin d, ← Finset.card_univ]
        refine Finset.card_bij (fun (i : Fin (2 * d - 1)) _ => (⟨i.1 - (d - 1), by omega⟩ : Fin d))
          ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro i₁ hi₁ i₂ hi₂ heq
          rw [Finset.mem_filter] at hi₁ hi₂
          exact Fin.ext (by have := congrArg Fin.val heq; simp at this; omega)
        · intro k _
          exact ⟨⟨d - 1 + k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by dsimp only; omega⟩, Fin.ext (by simp)⟩
      calc _ = ∏ _i ∈ Finset.univ.filter (fun i : Fin (2 * d - 1) => ¬ i.1 < d - 1), Nd ^ 2 :=
            Finset.prod_congr rfl fun i hi => by
              rw [dite_eq_right_iff.mpr fun h => absurd h (Finset.mem_filter.mp hi).2]
        _ = (Nd ^ 2) ^ d := by rw [Finset.prod_const, hcard]
    have htop : (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * d - 1) => i.1 < d - 1),
        if hi : i.1 < d - 1 then if mask ⟨i.1, hi⟩ then (1 : ℝ) else Nf ^ 2 else Nd ^ 2) =
        (Nf ^ 2) ^ (d - 1 - t) := by
      calc _ = ∏ k : Fin (d - 1), if mask k = true then (1 : ℝ) else Nf ^ 2 := by
            refine Finset.prod_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_
            · intro _ _; exact Finset.mem_univ _
            · intro i₁ _ i₂ _ h; exact Fin.ext (congrArg (Fin.val : Fin (d - 1) → ℕ) h)
            · intro k _
              exact ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, rfl⟩
            · intro i hi; simp [(Finset.mem_filter.mp hi).2]
        _ = (∏ _k ∈ Finset.univ.filter (fun k : Fin (d - 1) => mask k = true), (1 : ℝ)) *
            (∏ _k ∈ Finset.univ.filter (fun k : Fin (d - 1) => ¬ mask k = true), Nf ^ 2) := by
            rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k => mask k = true)]
            congr 1
            · exact Finset.prod_congr rfl fun k hk =>
                ite_eq_left_iff.mpr fun h => absurd (Finset.mem_filter.mp hk).2 h
            · exact Finset.prod_congr rfl fun k hk =>
                ite_eq_right_iff.mpr fun h => absurd h (Finset.mem_filter.mp hk).2
        _ = (Nf ^ 2) ^ (d - 1 - t) := by
            rw [Finset.prod_const_one, one_mul, Finset.prod_const]
            have hadd : (Finset.univ.filter fun k : Fin (d - 1) => mask k = true).card +
                (Finset.univ.filter fun k : Fin (d - 1) => ¬ mask k = true).card = d - 1 := by
              rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
                Finset.filter_union_filter_not_eq, Finset.card_univ, Fintype.card_fin]
            congr 1; omega
    rw [htop, hbot]; ring
  have hsq_le : |((critSylvesterSlice f d mask).det : ℝ)| ^ 2 ≤ (Nd ^ d * Nf ^ (d - 1 - t)) ^ 2 :=
    hhad.trans hprod_le
  have hrhs_nn : 0 ≤ Nd ^ d * Nf ^ (d - 1 - t) := by positivity
  nlinarith [abs_nonneg ((critSylvesterSlice f d mask).det : ℝ)]

/-- Core critical-value lower bound: if `f ∈ ℤ[X]` has degree `d ≥ 1`, all coefficients satisfy
`|f.coeff i| < 2 ^ τ` (so `1 ≤ τ`), and `x₀ : ℝ` is a critical point (`f'(x₀) = 0`) with
`0 < f(x₀)`, then `f(x₀) > 3^(d/2) / (2^((2d - 1)τ) * (d + 1)^(2d - 1/2))`. -/
private theorem crit_val_gt_basu_bound {f : ℤ[X]} {d τ : ℕ} (hd : 1 ≤ d)
    (hdeg : f.natDegree = d) (hτ : ∀ i, |(f.coeff i : ℤ)| < (2 : ℤ) ^ τ)
    {x₀ : ℝ} (hcrit : aeval x₀ f.derivative = 0) (hpos : 0 < aeval x₀ f) :
    (3 : ℝ) ^ ((d : ℝ) / 2) /
      ((2 : ℝ) ^ ((2 * (d : ℝ) - 1) * (τ : ℝ)) * ((d : ℝ) + 1) ^ (2 * (d : ℝ) - 1 / 2)) <
    aeval x₀ f := by
  have hτ_pos : 1 ≤ τ := by
    by_contra h0
    have hτ0 : τ = 0 := by omega
    have hfne : f ≠ 0 := by intro hf; subst hf; simp at hdeg; omega
    have hlead : 1 ≤ |f.coeff d| := by
      have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hfne
      rw [Polynomial.leadingCoeff, hdeg] at hlc
      have := abs_pos.mpr hlc; omega
    have hlt := hτ d
    rw [hτ0, pow_zero] at hlt; omega
  set m : ℝ := aeval x₀ f
  -- Denominator `D` of the Basu–Leroy–Roy bound.
  set D : ℝ := (2 : ℝ) ^ ((2 * (d : ℝ) - 1) * (τ : ℝ)) *
      ((d : ℝ) + 1) ^ (2 * (d : ℝ) - 1 / 2) / (3 : ℝ) ^ ((d : ℝ) / 2)
  have hD_pos : 0 < D := by positivity
  have hgoal_eq : (3 : ℝ) ^ ((d : ℝ) / 2) /
      ((2 : ℝ) ^ ((2 * (d : ℝ) - 1) * (τ : ℝ)) * ((d : ℝ) + 1) ^ (2 * (d : ℝ) - 1 / 2)) = D⁻¹ := by
    dsimp only [D]; field_simp
  rw [hgoal_eq]
  -- If `m ≥ 1`, since `D > 1`, `D⁻¹ < 1 ≤ m`.
  have hD_gt_one : 1 < D := by
    have h1 : (3 : ℝ) ^ ((d : ℝ) / 2) < ((d : ℝ) + 1) ^ (2 * (d : ℝ) - 1 / 2) := by
      have hd1 : (2 : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ d + 1)
      calc (3 : ℝ) ^ ((d : ℝ) / 2) < (4 : ℝ) ^ ((d : ℝ) / 2) :=
            Real.rpow_lt_rpow (by norm_num) (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ (d : ℝ) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            congr 1; ring
        _ ≤ ((d : ℝ) + 1) ^ (d : ℝ) := Real.rpow_le_rpow (by norm_num) hd1 (by positivity)
        _ < ((d : ℝ) + 1) ^ (2 * (d : ℝ) - 1 / 2) :=
            Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by
              have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
              linarith)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((2 * (d : ℝ) - 1) * (τ : ℝ)) := by
      apply Real.one_le_rpow (by norm_num)
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      exact mul_nonneg (by linarith) (Nat.cast_nonneg τ)
    dsimp only [D]
    rw [one_lt_div (by positivity)]
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) ((d : ℝ) / 2)]
  by_cases hm1 : 1 ≤ m
  · exact (inv_lt_one_of_one_lt₀ hD_gt_one).trans_le hm1
  · -- Case `0 < m < 1`: use `R = det (critSylvesterMat f d) ∈ ℤ[X]`.
    have hm_lt1 : m < 1 := not_le.mp hm1
    let R : ℤ[X] := (critSylvesterMat f d).det
    have hR_ne : R ≠ 0 := det_critSylvesterMat_ne_zero hd hdeg
    have hRm : aeval m R = 0 := aeval_det_critSylvesterMat_eq_zero hd hdeg.le hcrit
    -- Let `k₀` be the lowest-degree nonzero term of `R`.
    have hex : ∃ k : ℕ, R.coeff k ≠ 0 := by
      by_contra h0; push Not at h0
      exact hR_ne (by ext k; simp [h0 k])
    classical
    let k₀ := Nat.find hex
    have hk₀_ne : R.coeff k₀ ≠ 0 := Nat.find_spec hex
    have hk₀_min : ∀ j < k₀, R.coeff j = 0 := fun j hj => by
      by_contra hne; exact Nat.find_min hex hj hne
    have hRdeg : R.natDegree ≤ d - 1 := by
      rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro k hk
      dsimp only [R]
      rw [det_critSylvesterMat_eq_sum f d hd, ← Polynomial.lcoeff_apply, map_sum]
      simp only [Polynomial.lcoeff_apply]
      apply Finset.sum_eq_zero
      intro mask _
      have hcard_le : (Finset.univ.filter fun u : Fin (d - 1) => mask u = true).card ≤ d - 1 := by
        simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (d - 1))) _
      rw [coeff_C_mul_neg_X_pow, ite_eq_right_iff.mpr (fun h => absurd h (by omega))]
    have hk₀_le : k₀ ≤ d - 1 := (Polynomial.le_natDegree_of_ne_zero hk₀_ne).trans hRdeg
    -- Since `aeval m R = 0`, `|R.coeff k₀| * m^k₀ ≤ ∑_{j > k₀} |R.coeff j| * m^j`,
    -- hence `1 ≤ |R.coeff k₀| ≤ m * ∑_{j ≠ k₀} |R.coeff j| ≤ m * ∑_j |R.coeff j|`.
    have h1_le_m_sum : (1 : ℝ) ≤ m * ∑ j ∈ Finset.range d, |(R.coeff j : ℝ)| := by
      have haeval : ∑ j ∈ Finset.range d, (R.coeff j : ℝ) * m ^ j = 0 := by
        rw [← hRm, aeval_eq_sum_range' (by omega : R.natDegree < d)]
        simp [Algebra.smul_def]
      have hk₀_mem : k₀ ∈ Finset.range d := Finset.mem_range.mpr (by omega)
      rw [← Finset.add_sum_erase _ _ hk₀_mem] at haeval
      have heq_neg : (R.coeff k₀ : ℝ) * m ^ k₀ =
          -(∑ j ∈ (Finset.range d).erase k₀, (R.coeff j : ℝ) * m ^ j) := by linarith
      have habs : |(R.coeff k₀ : ℝ)| * m ^ k₀ ≤
          ∑ j ∈ (Finset.range d).erase k₀, |(R.coeff j : ℝ)| * m ^ j := by
        have h1 := congrArg abs heq_neg
        rw [abs_neg, abs_mul, abs_of_pos (pow_pos hpos k₀)] at h1
        rw [h1]
        calc |∑ j ∈ (Finset.range d).erase k₀, (R.coeff j : ℝ) * m ^ j|
            ≤ ∑ j ∈ (Finset.range d).erase k₀, |(R.coeff j : ℝ) * m ^ j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ j ∈ (Finset.range d).erase k₀, |(R.coeff j : ℝ)| * m ^ j := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [abs_mul, abs_of_pos (pow_pos hpos j)]
      have hterm_le : ∑ j ∈ (Finset.range d).erase k₀, |(R.coeff j : ℝ)| * m ^ j ≤
          m ^ (k₀ + 1) * ∑ j ∈ (Finset.range d).erase k₀, |(R.coeff j : ℝ)| := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j hj => ?_
        have hjne : j ≠ k₀ := Finset.ne_of_mem_erase hj
        by_cases hjlt : j < k₀
        · simp [hk₀_min j hjlt]
        · have hjge : k₀ + 1 ≤ j := by omega
          have hmp : m ^ j ≤ m ^ (k₀ + 1) := pow_le_pow_of_le_one hpos.le hm_lt1.le hjge
          nlinarith [abs_nonneg (R.coeff j : ℝ)]
      have hsub_le : ∑ j ∈ (Finset.range d).erase k₀, |(R.coeff j : ℝ)| ≤
          ∑ j ∈ Finset.range d, |(R.coeff j : ℝ)| :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun _ _ _ => abs_nonneg _
      have h1 : (1 : ℝ) ≤ |(R.coeff k₀ : ℝ)| := by
        have : (1 : ℤ) ≤ |R.coeff k₀| := by have := abs_pos.mpr hk₀_ne; omega
        exact_mod_cast this
      have h2 : m ^ k₀ ≤ m * m ^ k₀ * ∑ j ∈ Finset.range d, |(R.coeff j : ℝ)| := by
        have hmk : m ^ (k₀ + 1) = m * m ^ k₀ := by rw [pow_succ, mul_comm]
        have h3 := habs.trans hterm_le
        rw [hmk] at h3
        have h4 : (1 : ℝ) * m ^ k₀ ≤ |(R.coeff k₀ : ℝ)| * m ^ k₀ :=
          mul_le_mul_of_nonneg_right h1 (pow_nonneg hpos.le k₀)
        have h5 : m * m ^ k₀ * ∑ j ∈ (Finset.range d).erase k₀, |(R.coeff j : ℝ)| ≤
            m * m ^ k₀ * ∑ j ∈ Finset.range d, |(R.coeff j : ℝ)| :=
          mul_le_mul_of_nonneg_left hsub_le (by positivity)
        linarith
      have hmk_pos : 0 < m ^ k₀ := pow_pos hpos k₀
      nlinarith
    -- Bound `∑ j ∈ range d, |R.coeff j|` strictly below `D`.
    let Nf : ℝ := Real.sqrt (∑ k ∈ Finset.range (d + 1), (f.coeff k : ℝ) ^ 2)
    let Nd : ℝ := Real.sqrt (∑ k ∈ Finset.range d, (f.derivative.coeff k : ℝ) ^ 2)
    have hsum_R_le : ∑ j ∈ Finset.range d, |(R.coeff j : ℝ)| ≤ Nd ^ d * (Nf + 1) ^ (d - 1) := by
      have hRcoeff : ∀ j ∈ Finset.range d,
          |(R.coeff j : ℝ)| ≤ ∑ mask ∈ Finset.univ.filter (fun mask : Fin (d - 1) → Bool =>
            (Finset.univ.filter fun u : Fin (d - 1) => mask u = true).card = j),
              |((critSylvesterSlice f d mask).det : ℝ)| := by
        intro j _
        dsimp only [R]
        rw [det_critSylvesterMat_eq_sum f d hd, ← Polynomial.lcoeff_apply, map_sum, Int.cast_sum]
        simp only [Polynomial.lcoeff_apply]
        have hterm : ∀ mask : Fin (d - 1) → Bool,
            ((C (critSylvesterSlice f d mask).det *
              (-X) ^ (Finset.univ.filter fun u : Fin (d - 1) => mask u = true).card).coeff j : ℝ) =
            if (Finset.univ.filter fun u : Fin (d - 1) => mask u = true).card = j then
              ((critSylvesterSlice f d mask).det : ℝ) * (-1 : ℝ) ^ j
            else 0 := by
          intro mask
          rw [coeff_C_mul_neg_X_pow]
          split_ifs with hc
          · subst hc; push_cast; ring
          · simp
        simp_rw [hterm, ← Finset.sum_filter]
        calc |∑ mask ∈ _, ((critSylvesterSlice f d mask).det : ℝ) * (-1 : ℝ) ^ j|
            ≤ ∑ mask ∈ _, |((critSylvesterSlice f d mask).det : ℝ) * (-1 : ℝ) ^ j| :=
              Finset.abs_sum_le_sum_abs _ _
          _ = ∑ mask ∈ _, |((critSylvesterSlice f d mask).det : ℝ)| := by
              refine Finset.sum_congr rfl fun mask _ => ?_
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, mul_one]
      calc ∑ j ∈ Finset.range d, |(R.coeff j : ℝ)|
          ≤ ∑ j ∈ Finset.range d, ∑ mask ∈ Finset.univ.filter (fun mask : Fin (d - 1) → Bool =>
              (Finset.univ.filter fun u : Fin (d - 1) => mask u = true).card = j),
                |((critSylvesterSlice f d mask).det : ℝ)| := Finset.sum_le_sum hRcoeff
        _ = ∑ mask : Fin (d - 1) → Bool, |((critSylvesterSlice f d mask).det : ℝ)| := by
            rw [← Finset.sum_biUnion]
            · refine Finset.sum_congr ?_ fun _ _ => rfl
              ext mask
              simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
                true_and, iff_true]
              have hcle : (Finset.univ.filter fun u : Fin (d - 1) => mask u = true).card ≤
                  d - 1 := by
                simpa using Finset.card_filter_le (Finset.univ : Finset (Fin (d - 1))) _
              exact ⟨_, by omega, rfl⟩
            · intro j₁ _ j₂ _ hne
              refine Finset.disjoint_left.mpr fun mask h1 h2 => hne ?_
              rw [Finset.mem_filter] at h1 h2; exact h1.2.symm.trans h2.2
        _ ≤ ∑ mask : Fin (d - 1) → Bool,
              Nd ^ d *
                Nf ^ (d - 1 - (Finset.univ.filter fun u : Fin (d - 1) => mask u = true).card) :=
            Finset.sum_le_sum fun mask _ => abs_det_critSylvesterSlice_le f d hd hdeg.le mask
        _ = Nd ^ d * ∑ mask : Fin (d - 1) → Bool,
              Nf ^ (d - 1 - (Finset.univ.filter fun u : Fin (d - 1) => mask u = true).card) := by
            rw [← Finset.mul_sum]
        _ = Nd ^ d * (Nf + 1) ^ (d - 1) := by
            congr 1
            -- `∑ mask : Fin m → Bool, Nf ^ (m - |{u | mask u}|) = (Nf + 1) ^ m`.
            have hbin : ∀ m : ℕ, ∑ mask : Fin m → Bool,
                Nf ^ (m - (Finset.univ.filter fun u : Fin m => mask u = true).card) =
                (Nf + 1) ^ m := by
              intro m
              have hprod : (Nf + 1) ^ m = ∏ _u : Fin m, (Nf + 1) := by simp
              rw [hprod, Fintype.prod_add]
              refine Finset.sum_bij (fun (mask : Fin m → Bool) _ =>
                  Finset.univ.filter fun u : Fin m => mask u = false) ?_ ?_ ?_ ?_
              · intro _ _; exact Finset.mem_univ _
              · intro m₁ _ m₂ _ heq
                ext u
                have hmem : (u ∈ Finset.univ.filter fun u : Fin m => m₁ u = false) ↔
                    (u ∈ Finset.univ.filter fun u : Fin m => m₂ u = false) := by rw [heq]
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hmem
                cases h1 : m₁ u <;> cases h2 : m₂ u <;> simp_all
              · intro s _
                refine ⟨fun u => decide (u ∉ s), Finset.mem_univ _, ?_⟩
                ext u; simp
              · intro mask _
                simp only [Finset.prod_const_one, mul_one, Finset.prod_const]
                congr 1
                have hadd : (Finset.univ.filter fun u : Fin m => mask u = true).card +
                    (Finset.univ.filter fun u : Fin m => ¬ mask u = true).card = m := by
                  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not _ _ _),
                    Finset.filter_union_filter_not_eq, Finset.card_univ, Fintype.card_fin]
                have hneg : (Finset.univ.filter fun u : Fin m => ¬ mask u = true) =
                    Finset.univ.filter fun u : Fin m => mask u = false := by
                  ext u; simp
                rw [hneg] at hadd
                omega
            exact hbin (d - 1)
    -- Bound `Nf + 1 ≤ √(d + 1) * 2^τ` and `Nd < 2^τ * (d + 1)^(3/2) / √3`.
    have hcoeff_le : ∀ i, |(f.coeff i : ℝ)| ≤ (2 : ℝ) ^ τ - 1 := by
      intro i
      have h1 : |f.coeff i| ≤ (2 : ℤ) ^ τ - 1 := by have := hτ i; omega
      exact_mod_cast h1
    have hNf1 : Nf + 1 ≤ Real.sqrt ((d : ℝ) + 1) * (2 : ℝ) ^ τ := by
      have hsq : ∑ k ∈ Finset.range (d + 1), (f.coeff k : ℝ) ^ 2 ≤
          ((d : ℝ) + 1) * ((2 : ℝ) ^ τ - 1) ^ 2 := by
        calc ∑ k ∈ Finset.range (d + 1), (f.coeff k : ℝ) ^ 2
            ≤ ∑ _k ∈ Finset.range (d + 1), ((2 : ℝ) ^ τ - 1) ^ 2 := by
              refine Finset.sum_le_sum fun k _ => ?_
              have h1 := hcoeff_le k
              have h2 : (0 : ℝ) ≤ (2 : ℝ) ^ τ - 1 := by
                have : (1 : ℝ) ≤ (2 : ℝ) ^ τ := one_le_pow₀ (by norm_num); linarith
              rw [← sq_abs (f.coeff k : ℝ)]; nlinarith [abs_nonneg (f.coeff k : ℝ)]
          _ = ((d : ℝ) + 1) * ((2 : ℝ) ^ τ - 1) ^ 2 := by simp
      have hNf_le : Nf ≤ Real.sqrt ((d : ℝ) + 1) * ((2 : ℝ) ^ τ - 1) := by
        have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ τ - 1 := by
          have : (1 : ℝ) ≤ (2 : ℝ) ^ τ := one_le_pow₀ (by norm_num); linarith
        calc Nf ≤ Real.sqrt (((d : ℝ) + 1) * ((2 : ℝ) ^ τ - 1) ^ 2) := Real.sqrt_le_sqrt hsq
          _ = Real.sqrt ((d : ℝ) + 1) * Real.sqrt (((2 : ℝ) ^ τ - 1) ^ 2) :=
              Real.sqrt_mul (by positivity) _
          _ = Real.sqrt ((d : ℝ) + 1) * ((2 : ℝ) ^ τ - 1) := by rw [Real.sqrt_sq h2nn]
      have hsqrt_ge1 : 1 ≤ Real.sqrt ((d : ℝ) + 1) := by
        rw [Real.le_sqrt (by norm_num) (by positivity)]
        have : (1 : ℝ) ≤ (d : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) d]
        linarith
      linarith
    have hNd_lt : Nd < (2 : ℝ) ^ τ * Real.sqrt (((d : ℝ) + 1) ^ 3 / 3) := by
      have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ τ - 1 := by
        have : (1 : ℝ) ≤ (2 : ℝ) ^ τ := one_le_pow₀ (by norm_num); linarith
      have hsq : ∑ k ∈ Finset.range d, (f.derivative.coeff k : ℝ) ^ 2 <
          ((2 : ℝ) ^ τ) ^ 2 * (((d : ℝ) + 1) ^ 3 / 3) := by
        have h1 : ∑ k ∈ Finset.range d, (f.derivative.coeff k : ℝ) ^ 2 =
            ∑ k ∈ Finset.range d, ((k + 1 : ℕ) : ℝ) ^ 2 * (f.coeff (k + 1) : ℝ) ^ 2 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Polynomial.coeff_derivative]; push_cast; ring
        rw [h1]
        have h2 : ∑ k ∈ Finset.range d, ((k + 1 : ℕ) : ℝ) ^ 2 * (f.coeff (k + 1) : ℝ) ^ 2 ≤
            ((2 : ℝ) ^ τ) ^ 2 * ∑ k ∈ Finset.range (d + 1), (k : ℝ) ^ 2 := by
          rw [Finset.mul_sum]
          have hshift : ∑ k ∈ Finset.range (d + 1), ((2 : ℝ) ^ τ) ^ 2 * (k : ℝ) ^ 2 =
              ∑ k ∈ Finset.range d, ((2 : ℝ) ^ τ) ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by
            rw [Finset.sum_range_succ']
            simp
          rw [hshift]
          refine Finset.sum_le_sum fun k _ => ?_
          have hc := hcoeff_le (k + 1)
          have hcsq : (f.coeff (k + 1) : ℝ) ^ 2 ≤ ((2 : ℝ) ^ τ) ^ 2 := by
            rw [← sq_abs (f.coeff (k + 1) : ℝ)]
            nlinarith [abs_nonneg (f.coeff (k + 1) : ℝ)]
          nlinarith [sq_nonneg ((k + 1 : ℕ) : ℝ)]
        have h3 := sum_sq_range_lt_cube_div_three d
        have hpow_pos : (0 : ℝ) < ((2 : ℝ) ^ τ) ^ 2 := by positivity
        nlinarith
      calc Nd < Real.sqrt (((2 : ℝ) ^ τ) ^ 2 * (((d : ℝ) + 1) ^ 3 / 3)) :=
            Real.sqrt_lt_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _) hsq
        _ = Real.sqrt (((2 : ℝ) ^ τ) ^ 2) * Real.sqrt (((d : ℝ) + 1) ^ 3 / 3) :=
            Real.sqrt_mul (by positivity) _
        _ = (2 : ℝ) ^ τ * Real.sqrt (((d : ℝ) + 1) ^ 3 / 3) := by
            rw [Real.sqrt_sq (by positivity)]
    have hprod_lt_D : Nd ^ d * (Nf + 1) ^ (d - 1) < D := by
      have hNd_pow : Nd ^ d < ((2 : ℝ) ^ τ * Real.sqrt (((d : ℝ) + 1) ^ 3 / 3)) ^ d :=
        pow_lt_pow_left₀ hNd_lt (Real.sqrt_nonneg _) (by omega)
      have hNf_pow : (Nf + 1) ^ (d - 1) ≤ (Real.sqrt ((d : ℝ) + 1) * (2 : ℝ) ^ τ) ^ (d - 1) :=
        pow_le_pow_left₀ (by positivity) hNf1 (d - 1)
      have hmul_lt : Nd ^ d * (Nf + 1) ^ (d - 1) <
          ((2 : ℝ) ^ τ * Real.sqrt (((d : ℝ) + 1) ^ 3 / 3)) ^ d *
            (Real.sqrt ((d : ℝ) + 1) * (2 : ℝ) ^ τ) ^ (d - 1) := by
        have hpos1 : 0 < (Real.sqrt ((d : ℝ) + 1) * (2 : ℝ) ^ τ) ^ (d - 1) := by positivity
        have hpos2 : 0 ≤ Nd ^ d := by positivity
        calc Nd ^ d * (Nf + 1) ^ (d - 1)
            ≤ Nd ^ d * (Real.sqrt ((d : ℝ) + 1) * (2 : ℝ) ^ τ) ^ (d - 1) :=
              mul_le_mul_of_nonneg_left hNf_pow hpos2
          _ < _ := mul_lt_mul_of_pos_right hNd_pow hpos1
      refine hmul_lt.trans_eq ?_
      -- Simplify the RHS algebraically into `D`.
      have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by positivity
      have hsqrt1 : Real.sqrt (((d : ℝ) + 1) ^ 3 / 3) =
          ((d : ℝ) + 1) ^ ((3 : ℝ) / 2) / (3 : ℝ) ^ ((1 : ℝ) / 2) := by
        rw [Real.sqrt_div (by positivity), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
          ← Real.rpow_natCast ((d : ℝ) + 1) 3, ← Real.rpow_mul hd1_pos.le]
        norm_num
      have hsqrt2 : Real.sqrt ((d : ℝ) + 1) = ((d : ℝ) + 1) ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow _
      rw [hsqrt1, hsqrt2, mul_pow, mul_pow, div_pow]
      simp only [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2),
        ← Real.rpow_mul hd1_pos.le, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      have hd_sub : ((d - 1 : ℕ) : ℝ) = (d : ℝ) - 1 := by
        rw [Nat.cast_sub hd]; simp
      rw [hd_sub]
      dsimp only [D]
      have h2exp : (τ : ℝ) * (d : ℝ) + (τ : ℝ) * ((d : ℝ) - 1) = (2 * (d : ℝ) - 1) * (τ : ℝ) := by
        ring
      have hdexp : (3 : ℝ) / 2 * (d : ℝ) + 1 / 2 * ((d : ℝ) - 1) = 2 * (d : ℝ) - 1 / 2 := by ring
      have h3exp : (1 : ℝ) / 2 * (d : ℝ) = (d : ℝ) / 2 := by ring
      calc (2 : ℝ) ^ ((τ : ℝ) * (d : ℝ)) *
            (((d : ℝ) + 1) ^ ((3 : ℝ) / 2 * (d : ℝ)) / (3 : ℝ) ^ ((1 : ℝ) / 2 * (d : ℝ))) *
            (((d : ℝ) + 1) ^ ((1 : ℝ) / 2 * ((d : ℝ) - 1)) *
              (2 : ℝ) ^ ((τ : ℝ) * ((d : ℝ) - 1)))
          = ((2 : ℝ) ^ ((τ : ℝ) * (d : ℝ)) * (2 : ℝ) ^ ((τ : ℝ) * ((d : ℝ) - 1))) *
            (((d : ℝ) + 1) ^ ((3 : ℝ) / 2 * (d : ℝ)) *
              ((d : ℝ) + 1) ^ ((1 : ℝ) / 2 * ((d : ℝ) - 1))) /
            (3 : ℝ) ^ ((1 : ℝ) / 2 * (d : ℝ)) := by ring
        _ = (2 : ℝ) ^ ((2 * (d : ℝ) - 1) * (τ : ℝ)) *
            ((d : ℝ) + 1) ^ (2 * (d : ℝ) - 1 / 2) / (3 : ℝ) ^ ((d : ℝ) / 2) := by
            rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), ← Real.rpow_add hd1_pos,
              h2exp, hdexp, h3exp]
    have hsum_lt_D : ∑ j ∈ Finset.range d, |(R.coeff j : ℝ)| < D :=
      hsum_R_le.trans_lt hprod_lt_D
    have h1_lt : (1 : ℝ) < m * D :=
      lt_of_le_of_lt h1_le_m_sum (mul_lt_mul_of_pos_left hsum_lt_D hpos)
    rw [inv_lt_iff_one_lt_mul₀ hD_pos]
    linarith

/-- **Theorem (`thm:minpolyfval`, Basu–Leroy–Roy 2009 Thm 1.2)**:
If `f ∈ ℤ[X]` has degree `d ≥ 1`, all coefficients have bit-size at most `τ` (`|a_i| < 2 ^ τ`),
and `f` takes only positive values on `[0, 1]`, then for all `x ∈ [0, 1]`,
`f(x) > 3^(d/2) / (2^((2d - 1)τ) * (d + 1)^(2d - 1/2))`. -/
theorem minVal_posPoly_on_Icc {f : ℤ[X]} {d τ : ℕ} (hd : 1 ≤ d)
    (hdeg : f.natDegree = d) (hτ : ∀ i, |(f.coeff i : ℤ)| < (2 : ℤ) ^ τ)
    (hpos : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < aeval x f) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (3 : ℝ) ^ ((d : ℝ) / 2) /
        ((2 : ℝ) ^ ((2 * (d : ℝ) - 1) * (τ : ℝ)) * ((d : ℝ) + 1) ^ (2 * (d : ℝ) - 1 / 2)) <
      aeval x f := by
  have hcont : ContinuousOn (fun x : ℝ => aeval x f) (Set.Icc 0 1) := by
    have : (fun x : ℝ => aeval x f) = fun x : ℝ => (f.map (Int.castRingHom ℝ)).eval x := by
      funext x; rw [aeval_def, eval₂_eq_eval_map]; rfl
    rw [this]; exact (f.map (Int.castRingHom ℝ)).continuous.continuousOn
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ :=
    isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr zero_le_one) hcont
  suffices hmin : (3 : ℝ) ^ ((d : ℝ) / 2) /
      ((2 : ℝ) ^ ((2 * (d : ℝ) - 1) * (τ : ℝ)) * ((d : ℝ) + 1) ^ (2 * (d : ℝ) - 1 / 2)) <
      aeval x₀ f from fun x hx => lt_of_lt_of_le hmin (hx₀_min hx)
  have hτ_pos : 1 ≤ τ := by
    by_contra h0
    have hτ0 : τ = 0 := by omega
    have hfne : f ≠ 0 := by intro hf; subst hf; simp at hdeg; omega
    have hlead : 1 ≤ |f.coeff d| := by
      have hlc : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hfne
      rw [Polynomial.leadingCoeff, hdeg] at hlc
      have := abs_pos.mpr hlc; omega
    have hlt := hτ d; rw [hτ0, pow_zero] at hlt; omega
  have hrhs_lt1 : (3 : ℝ) ^ ((d : ℝ) / 2) /
      ((2 : ℝ) ^ ((2 * (d : ℝ) - 1) * (τ : ℝ)) * ((d : ℝ) + 1) ^ (2 * (d : ℝ) - 1 / 2)) < 1 := by
    rw [div_lt_one (by positivity)]
    have hd1 : (2 : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast (by omega : 2 ≤ d + 1)
    have h1 : (3 : ℝ) ^ ((d : ℝ) / 2) < ((d : ℝ) + 1) ^ (2 * (d : ℝ) - 1 / 2) := by
      calc (3 : ℝ) ^ ((d : ℝ) / 2) < (4 : ℝ) ^ ((d : ℝ) / 2) :=
            Real.rpow_lt_rpow (by norm_num) (by norm_num) (by positivity)
        _ = (2 : ℝ) ^ (d : ℝ) := by
            rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            congr 1; ring
        _ ≤ ((d : ℝ) + 1) ^ (d : ℝ) := Real.rpow_le_rpow (by norm_num) hd1 (by positivity)
        _ < ((d : ℝ) + 1) ^ (2 * (d : ℝ) - 1 / 2) :=
            Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by
              have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
              linarith)
    have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ ((2 * (d : ℝ) - 1) * (τ : ℝ)) := by
      apply Real.one_le_rpow (by norm_num)
      have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      exact mul_nonneg (by linarith) (Nat.cast_nonneg τ)
    nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 3) ((d : ℝ) / 2)]
  by_cases hbd : x₀ = 0 ∨ x₀ = 1
  · rcases hbd with rfl | rfl
    · have h0 : aeval (0 : ℝ) f = ((f.eval 0 : ℤ) : ℝ) := by
        rw [aeval_def, eval₂_eq_eval_map]; simp
      have hposZ : 0 < f.eval 0 := by have := hpos 0 hx₀_mem; rw [h0] at this; exact_mod_cast this
      have hge1 : (1 : ℝ) ≤ aeval (0 : ℝ) f := by rw [h0]; exact_mod_cast (by omega : 1 ≤ f.eval 0)
      linarith
    · have h1 : aeval (1 : ℝ) f = ((f.eval 1 : ℤ) : ℝ) := by
        rw [aeval_def, eval₂_eq_eval_map]; simp
      have hposZ : 0 < f.eval 1 := by have := hpos 1 hx₀_mem; rw [h1] at this; exact_mod_cast this
      have hge1 : (1 : ℝ) ≤ aeval (1 : ℝ) f := by rw [h1]; exact_mod_cast (by omega : 1 ≤ f.eval 1)
      linarith
  · -- Interior minimum `x₀ ∈ (0, 1)`: `f'(x₀) = 0`.
    have hx₀_int : x₀ ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_le_of_ne hx₀_mem.1 (by tauto),
      lt_of_le_of_ne hx₀_mem.2 (by tauto)⟩
    have hloc : IsLocalMin (fun x : ℝ => aeval x f) x₀ :=
      hx₀_min.isLocalMin (Icc_mem_nhds hx₀_int.1 hx₀_int.2)
    have hderiv : HasDerivAt (fun x : ℝ => aeval x f) (aeval x₀ f.derivative) x₀ := by
      have heq : (fun x : ℝ => aeval x f) = fun x : ℝ => (f.map (Int.castRingHom ℝ)).eval x := by
        funext x; rw [aeval_def, eval₂_eq_eval_map]; rfl
      have hdeq : aeval x₀ f.derivative = (f.map (Int.castRingHom ℝ)).derivative.eval x₀ := by
        rw [aeval_def, eval₂_eq_eval_map, Polynomial.derivative_map]; rfl
      rw [heq, hdeq]
      exact (f.map (Int.castRingHom ℝ)).hasDerivAt x₀
    have hcrit : aeval x₀ f.derivative = 0 := hderiv.deriv ▸ hloc.deriv_eq_zero
    exact crit_val_gt_basu_bound hd hdeg hτ hcrit (hpos x₀ hx₀_mem)

/-- **Lemma (`lem:minvalpospoly`)**: If `f ∈ ℤ[X]` has degree `d ≥ 1`, all coefficients satisfy
`|a_i| < 2 ^ τ`, and `f(x) > 0` for all `x ∈ ℝ`, then for all `x ∈ ℝ`,
`f(x) > 3^(d/2) / (2^((2d - 1)τ) * (d + 1)^(2d - 1/2))`. -/
theorem minVal_posPoly_on_univ {f : ℤ[X]} {d τ : ℕ} (hd : 1 ≤ d)
    (hdeg : f.natDegree = d) (hτ : ∀ i, |(f.coeff i : ℤ)| < (2 : ℤ) ^ τ)
    (hpos : ∀ x : ℝ, 0 < aeval x f) :
    ∀ x : ℝ,
      (3 : ℝ) ^ ((d : ℝ) / 2) /
        ((2 : ℝ) ^ ((2 * (d : ℝ) - 1) * (τ : ℝ)) * ((d : ℝ) + 1) ^ (2 * (d : ℝ) - 1 / 2)) <
      aeval x f := by
  -- A strictly positive real polynomial of degree `d ≥ 1` has `f(x) → +∞` as `|x| → ∞`,
  -- hence attains a global minimum `x₀ ∈ ℝ` where `f'(x₀) = 0`.
  let fR : ℝ[X] := f.map (Int.castRingHom ℝ)
  have hfR_eval : ∀ x : ℝ, aeval x f = fR.eval x := fun x => by
    rw [aeval_def, eval₂_eq_eval_map]; rfl
  have hdegR : fR.natDegree = d := by
    rw [Polynomial.natDegree_map_eq_of_injective Int.cast_injective, hdeg]
  have hfR_pos : ∀ x : ℝ, 0 < fR.eval x := fun x => hfR_eval x ▸ hpos x
  have hfR_ne : fR ≠ 0 := by intro h0; rw [h0] at hdegR; simp at hdegR; omega
  have heven : Even d := by
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    have hlc : fR.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hfR_ne
    rcases lt_or_gt_of_ne hlc with hneg | hpos_lc
    · have ht : Filter.Tendsto (fun x => (-fR).eval x) Filter.atTop Filter.atTop :=
        Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := -fR)
          (by rw [Polynomial.degree_neg, Polynomial.degree_eq_natDegree hfR_ne, hdegR]
              exact_mod_cast (by omega : 0 < d))
          (by rw [Polynomial.leadingCoeff_neg]; linarith)
      obtain ⟨x, hx⟩ := (ht.eventually (Filter.eventually_gt_atTop 0)).exists
      simp only [Polynomial.eval_neg, Left.neg_pos_iff] at hx
      linarith [hfR_pos x]
    · have hcomp : (fR.comp (-X)).leadingCoeff < 0 := by
        rw [Polynomial.leadingCoeff_comp
            (by rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]; norm_num),
          Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X, hdegR, hodd.neg_one_pow]
        linarith
      have hdeg_comp : (fR.comp (-X)).natDegree = d := by
        rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X,
          mul_one, hdegR]
      have hcomp_ne : fR.comp (-X) ≠ 0 := by
        intro h0; rw [h0] at hdeg_comp; simp at hdeg_comp; omega
      have ht : Filter.Tendsto (fun x => (-(fR.comp (-X))).eval x) Filter.atTop Filter.atTop :=
        Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := -(fR.comp (-X)))
          (by rw [Polynomial.degree_neg, Polynomial.degree_eq_natDegree hcomp_ne, hdeg_comp]
              exact_mod_cast (by omega : 0 < d))
          (by rw [Polynomial.leadingCoeff_neg]; linarith)
      obtain ⟨x, hx⟩ := (ht.eventually (Filter.eventually_gt_atTop 0)).exists
      simp only [Polynomial.eval_neg, Polynomial.eval_comp, Polynomial.eval_X,
        Left.neg_pos_iff] at hx
      linarith [hfR_pos (-x)]
  have hlc_pos : 0 < fR.leadingCoeff := by
    by_contra hle
    push Not at hle
    have hlc_ne : fR.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hfR_ne
    have hneg : fR.leadingCoeff < 0 := lt_of_le_of_ne hle hlc_ne
    have ht : Filter.Tendsto (fun x => (-fR).eval x) Filter.atTop Filter.atTop :=
      Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := -fR)
        (by rw [Polynomial.degree_neg, Polynomial.degree_eq_natDegree hfR_ne, hdegR]
            exact_mod_cast (by omega : 0 < d))
        (by rw [Polynomial.leadingCoeff_neg]; linarith)
    obtain ⟨x, hx⟩ := (ht.eventually (Filter.eventually_gt_atTop 0)).exists
    simp only [Polynomial.eval_neg, Left.neg_pos_iff] at hx
    linarith [hfR_pos x]
  have ht_pos : Filter.Tendsto (fun x => fR.eval x) Filter.atTop Filter.atTop :=
    Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := fR)
      (by rw [Polynomial.degree_eq_natDegree hfR_ne, hdegR]; exact_mod_cast (by omega : 0 < d))
      hlc_pos.le
  have ht_neg : Filter.Tendsto (fun x => fR.eval (-x)) Filter.atTop Filter.atTop := by
    have hcomp_lc : 0 ≤ (fR.comp (-X)).leadingCoeff := by
      rw [Polynomial.leadingCoeff_comp
          (by rw [Polynomial.natDegree_neg, Polynomial.natDegree_X]; norm_num),
        Polynomial.leadingCoeff_neg, Polynomial.leadingCoeff_X, hdegR, heven.neg_one_pow, mul_one]
      exact hlc_pos.le
    have hcomp_deg : (fR.comp (-X)).natDegree = d := by
      rw [Polynomial.natDegree_comp, Polynomial.natDegree_neg, Polynomial.natDegree_X,
        mul_one, hdegR]
    have hcomp_ne : fR.comp (-X) ≠ 0 := by
      intro h0; rw [h0] at hcomp_deg; simp at hcomp_deg; omega
    have ht := Polynomial.tendsto_atTop_of_leadingCoeff_nonneg (P := fR.comp (-X))
      (by rw [Polynomial.degree_eq_natDegree hcomp_ne, hcomp_deg]
          exact_mod_cast (by omega : 0 < d))
      hcomp_lc
    simpa [Polynomial.eval_comp] using ht
  -- Find `R > 0` such that `fR(x) ≥ fR(0)` for `|x| > R`, then minimize on `[-R, R]`.
  obtain ⟨R₁, hR₁⟩ :=
    Filter.eventually_atTop.mp (ht_pos.eventually (Filter.eventually_ge_atTop (fR.eval 0)))
  obtain ⟨R₂, hR₂⟩ :=
    Filter.eventually_atTop.mp (ht_neg.eventually (Filter.eventually_ge_atTop (fR.eval 0)))
  let R : ℝ := max (max R₁ R₂) 1
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by linarith : -R ≤ R)) fR.continuous.continuousOn
  have hx₀_global : ∀ x : ℝ, fR.eval x₀ ≤ fR.eval x := by
    intro x
    by_cases hmem : x ∈ Set.Icc (-R) R
    · exact hx₀_min hmem
    · have h0le : fR.eval x₀ ≤ fR.eval 0 := hx₀_min ⟨by linarith, by linarith⟩
      have hxne : x ≠ 0 := fun h0 => hmem (h0 ▸ ⟨by linarith, by linarith⟩)
      rcases lt_or_gt_of_ne hxne with hneg | hpos_x
      · have hxle : R₂ ≤ -x := by
          have : x < -R := by
            by_contra hge; exact hmem ⟨not_lt.mp hge, by linarith⟩
          have : R₂ ≤ R := le_trans (le_max_right _ _) (le_max_left _ _)
          linarith
        exact h0le.trans (by simpa using hR₂ (-x) hxle)
      · have hxge : R₁ ≤ x := by
          have : R < x := by
            by_contra hle; exact hmem ⟨by linarith, not_lt.mp hle⟩
          have : R₁ ≤ R := le_trans (le_max_left _ _) (le_max_left _ _)
          linarith
        exact h0le.trans (hR₁ x hxge)
  have hloc : IsLocalMin (fun x : ℝ => fR.eval x) x₀ :=
    Filter.Eventually.of_forall hx₀_global
  have hcrit : aeval x₀ f.derivative = 0 := by
    have hdeq : aeval x₀ f.derivative = fR.derivative.eval x₀ := by
      rw [aeval_def, eval₂_eq_eval_map, Polynomial.derivative_map]; rfl
    rw [hdeq]
    exact (fR.hasDerivAt x₀).deriv ▸ hloc.deriv_eq_zero
  intro x
  calc _ < aeval x₀ f := crit_val_gt_basu_bound hd hdeg hτ hcrit (hpos x₀)
    _ ≤ aeval x f := by rw [hfR_eval, hfR_eval]; exact hx₀_global x

end Papers.arxiv_2403_00115
