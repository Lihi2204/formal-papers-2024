module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergő Nemes, "Asymptotic expansions for the
   generalised trigonometric integral and its zeros", arXiv:2412.19174,
   https://arxiv.org/abs/2412.19174, DOI: https://doi.org/10.1016/j.jmaa.2025.129463. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.Order.Interval.Finset.SuccPred
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Basic.Complex.BigOperators
import Mathlib.RingTheory.Polynomial.Tower
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Appendix A (Part 1): Phase Asymptotic Coefficients `t_n(x)` and Table 1

This module formalizes the first half of Appendix A and Table 1 of Gergő Nemes, *Asymptotic
expansions for the generalised trigonometric integral and its zeros*, `arXiv:2412.19174`: the
removable-singularity Pochhammer quotient polynomials `(x)_{2k+1}/(x+k)` and `(x)_{2n+2}/(x+n+1)`,
the integer phase coefficient polynomials `t_n(x)`, their formal power series derivation
`M^2 * \varphi' = f`, and explicit formulas and positivity for `0 \le n \le 5`. The reversion
polynomials `d_{n,k}(x)` and `c_n(x)` and Table 2 are in
`Papers.arxiv-2412.19174.ReversionCoefficients`.
-/

public section

namespace Papers.arxiv_2412_19174

open scoped BigOperators PowerSeries
open Polynomial Finset

/-! ### 1. Removable-singularity Pochhammer quotient polynomials -/

section PochhammerQuots

/-- The integer polynomial representing `(x)_{2k+1} / (x + k)` with the factor `(x + k)`
cancelled cleanly. -/
noncomputable def pochhammerQuotOdd (k : ℕ) : Polynomial ℤ :=
  ascPochhammer ℤ k * (ascPochhammer ℤ k).comp (Polynomial.X + Polynomial.C (k + 1 : ℤ))

/-- Explicit unfolding lemma for `pochhammerQuotOdd`. -/
theorem pochhammerQuotOdd_def (k : ℕ) :
    pochhammerQuotOdd k =
      ascPochhammer ℤ k * (ascPochhammer ℤ k).comp (Polynomial.X + Polynomial.C (k + 1 : ℤ)) := by
  with_unfolding_all rfl

/-- The integer polynomial representing `(x)_{2n+2} / (x + n + 1)` with the factor
`(x + n + 1)` cancelled cleanly. -/
noncomputable def pochhammerQuotEven (n : ℕ) : Polynomial ℤ :=
  ascPochhammer ℤ (n + 1) * (ascPochhammer ℤ n).comp (Polynomial.X + Polynomial.C (n + 2 : ℤ))

/-- Explicit unfolding lemma for `pochhammerQuotEven`. -/
theorem pochhammerQuotEven_def (n : ℕ) :
    pochhammerQuotEven n =
      ascPochhammer ℤ (n + 1) *
        (ascPochhammer ℤ n).comp (Polynomial.X + Polynomial.C (n + 2 : ℤ)) := by
  with_unfolding_all rfl

/-- The removable-singularity coefficient `(1 - a)_{2n+1} / (n + 1 - a)` of `M^2(a, z)`. -/
noncomputable def modulusSqCoeff (n : ℕ) (a : ℂ) : ℂ :=
  Polynomial.aeval (1 - a) (pochhammerQuotOdd n)

/-- Explicit unfolding lemma for `modulusSqCoeff`. -/
theorem modulusSqCoeff_def (n : ℕ) (a : ℂ) :
    modulusSqCoeff n a = Polynomial.aeval (1 - a) (pochhammerQuotOdd n) := by
  with_unfolding_all rfl

@[simp, grind =]
theorem pochhammerQuotOdd_zero : pochhammerQuotOdd 0 = 1 := by
  simp [pochhammerQuotOdd_def]

@[simp, grind =]
theorem pochhammerQuotEven_zero : pochhammerQuotEven 0 = Polynomial.X := by
  simp [pochhammerQuotEven_def]

@[simp, grind =]
theorem modulusSqCoeff_zero (a : ℂ) : modulusSqCoeff 0 a = 1 := by
  simp [modulusSqCoeff_def]

theorem pochhammerQuotOdd_mul_X_add (k : ℕ) :
    pochhammerQuotOdd k * (Polynomial.X + Polynomial.C (k : ℤ)) = ascPochhammer ℤ (2 * k + 1) := by
  rw [pochhammerQuotOdd_def]
  have h1 : ascPochhammer ℤ k * (Polynomial.X + Polynomial.C (k : ℤ)) =
      ascPochhammer ℤ (k + 1) := by rw [ascPochhammer_succ_right]; simp
  have hc : (Polynomial.X + Polynomial.C (k + 1 : ℤ) : Polynomial ℤ) =
      Polynomial.X + ((k + 1 : ℕ) : Polynomial ℤ) := by simp [eq_intCast]
  calc
    ascPochhammer ℤ k * (ascPochhammer ℤ k).comp (Polynomial.X + Polynomial.C (k + 1 : ℤ)) *
        (Polynomial.X + Polynomial.C (k : ℤ))
      = ascPochhammer ℤ (k + 1) *
          (ascPochhammer ℤ k).comp (Polynomial.X + ((k + 1 : ℕ) : Polynomial ℤ)) := by
        rw [mul_right_comm, h1, hc]
    _ = ascPochhammer ℤ (2 * k + 1) := by
        rw [ascPochhammer_mul, show k + 1 + k = 2 * k + 1 by ring]

theorem pochhammerQuotEven_mul_X_add (n : ℕ) :
    pochhammerQuotEven n * (Polynomial.X + Polynomial.C (n + 1 : ℤ)) =
      ascPochhammer ℤ (2 * n + 2) := by
  rw [pochhammerQuotEven_def]
  have h1 : ascPochhammer ℤ (n + 1) * (Polynomial.X + Polynomial.C (n + 1 : ℤ)) =
      ascPochhammer ℤ (n + 2) := by
    rw [ascPochhammer_succ_right (S := ℤ) (n + 1)]; simp [eq_intCast]
  have hc : (Polynomial.X + Polynomial.C (n + 2 : ℤ) : Polynomial ℤ) =
      Polynomial.X + ((n + 2 : ℕ) : Polynomial ℤ) := by simp [eq_intCast]
  calc
    ascPochhammer ℤ (n + 1) *
          (ascPochhammer ℤ n).comp (Polynomial.X + Polynomial.C (n + 2 : ℤ)) *
        (Polynomial.X + Polynomial.C (n + 1 : ℤ))
      = ascPochhammer ℤ (n + 2) *
          (ascPochhammer ℤ n).comp (Polynomial.X + ((n + 2 : ℕ) : Polynomial ℤ)) := by
        rw [mul_right_comm, h1, hc]
    _ = ascPochhammer ℤ (2 * n + 2) := by
        rw [ascPochhammer_mul, show n + 2 + n = 2 * n + 2 by ring]

theorem dvd_ascPochhammer_odd (k : ℕ) :
    (Polynomial.X + Polynomial.C (k : ℤ)) ∣ ascPochhammer ℤ (2 * k + 1) :=
  ⟨pochhammerQuotOdd k, by rw [← pochhammerQuotOdd_mul_X_add, mul_comm]⟩

theorem dvd_ascPochhammer_even (n : ℕ) :
    (Polynomial.X + Polynomial.C (n + 1 : ℤ)) ∣ ascPochhammer ℤ (2 * n + 2) :=
  ⟨pochhammerQuotEven n, by rw [← pochhammerQuotEven_mul_X_add, mul_comm]⟩

theorem monic_pochhammerQuotOdd (k : ℕ) : (pochhammerQuotOdd k).Monic := by
  rw [pochhammerQuotOdd_def]
  exact (monic_ascPochhammer ℤ k).mul ((monic_ascPochhammer ℤ k).comp_X_add_C _)

theorem natDegree_pochhammerQuotOdd (k : ℕ) : (pochhammerQuotOdd k).natDegree = 2 * k := by
  rw [pochhammerQuotOdd_def, (monic_ascPochhammer ℤ k).natDegree_mul
    ((monic_ascPochhammer ℤ k).comp_X_add_C _), ascPochhammer_natDegree,
    natDegree_comp_eq_of_mul_ne_zero]
  · rw [ascPochhammer_natDegree, natDegree_X_add_C, mul_one]; ring
  · rw [(monic_ascPochhammer ℤ k).leadingCoeff, (monic_X_add_C _).leadingCoeff, one_pow, one_mul]
    exact one_ne_zero

theorem monic_pochhammerQuotEven (n : ℕ) : (pochhammerQuotEven n).Monic := by
  rw [pochhammerQuotEven_def]
  exact (monic_ascPochhammer ℤ (n + 1)).mul ((monic_ascPochhammer ℤ n).comp_X_add_C _)

theorem natDegree_pochhammerQuotEven (n : ℕ) : (pochhammerQuotEven n).natDegree = 2 * n + 1 := by
  rw [pochhammerQuotEven_def, (monic_ascPochhammer ℤ (n + 1)).natDegree_mul
    ((monic_ascPochhammer ℤ n).comp_X_add_C _), ascPochhammer_natDegree,
    natDegree_comp_eq_of_mul_ne_zero]
  · rw [ascPochhammer_natDegree, natDegree_X_add_C, mul_one]; ring
  · rw [(monic_ascPochhammer ℤ n).leadingCoeff, (monic_X_add_C _).leadingCoeff, one_pow, one_mul]
    exact one_ne_zero

theorem modulusSqCoeff_mul_sub (n : ℕ) (a : ℂ) :
    modulusSqCoeff n a * ((n : ℂ) + 1 - a) = (ascPochhammer ℂ (2 * n + 1)).eval (1 - a) := by
  rw [modulusSqCoeff_def]
  have h : Polynomial.aeval (1 - a) (pochhammerQuotOdd n) *
      Polynomial.aeval (1 - a) (Polynomial.X + Polynomial.C (n : ℤ)) =
      Polynomial.aeval (1 - a) (ascPochhammer ℤ (2 * n + 1)) := by
    rw [← map_mul, pochhammerQuotOdd_mul_X_add]
  have h1 : Polynomial.aeval (1 - a) (Polynomial.X + Polynomial.C (n : ℤ)) =
      (n : ℂ) + 1 - a := by
    simp only [map_add, aeval_X, map_natCast]
    ring
  have h2 : Polynomial.aeval (1 - a) (ascPochhammer ℤ (2 * n + 1)) =
      (ascPochhammer ℂ (2 * n + 1)).eval (1 - a) := by
    rw [aeval_def, ← ascPochhammer_eval₂]
  rwa [h1, h2] at h

theorem modulusSqCoeff_eq_div {n : ℕ} {a : ℂ} (ha : (n : ℂ) + 1 - a ≠ 0) :
    modulusSqCoeff n a = (ascPochhammer ℂ (2 * n + 1)).eval (1 - a) / ((n : ℂ) + 1 - a) :=
  eq_div_of_mul_eq ha (modulusSqCoeff_mul_sub n a)

theorem modulusSqCoeff_ofReal_im (n : ℕ) (a : ℝ) : (modulusSqCoeff n (a : ℂ)).im = 0 := by
  rw [modulusSqCoeff_def, ← Complex.ofReal_one, ← Complex.ofReal_sub]
  have h : Polynomial.aeval ((1 - a : ℝ) : ℂ) (pochhammerQuotOdd n) =
      ((Polynomial.aeval (1 - a) (pochhammerQuotOdd n) : ℝ) : ℂ) := by
    rw [aeval_def, aeval_def, ← Complex.ofRealHom_eq_coe]
    have hc : (algebraMap ℤ ℂ : ℤ →+* ℂ) = Complex.ofRealHom.comp (algebraMap ℤ ℝ) :=
      RingHom.ext_int _ _
    rw [hc, ← hom_eval₂]; rfl
  rw [h, Complex.ofReal_im]

end PochhammerQuots

/-! ### 2. Phase asymptotic coefficient polynomials `t_n(x) ∈ ℤ[X]` and Table 1 -/

section PhasePoly

/-- The phase asymptotic coefficient polynomial `t_n(x) ∈ ℤ[X]` from eq. (A.5),
defined recursively by `t_0(x) = x` and
`t_n(x) = (n + 1) * pochhammerQuotEven n - ∑ k ∈ Icc 1 n, pochhammerQuotOdd k * t_{n - k}(x)`. -/
noncomputable def phasePoly : ℕ → Polynomial ℤ
  | 0 => Polynomial.X
  | n + 1 =>
    Polynomial.C ((n : ℤ) + 2) * pochhammerQuotEven (n + 1) -
      ∑ k ∈ (Finset.Icc 1 (n + 1)).attach,
        pochhammerQuotOdd k.1 *
          have : n + 1 - k.1 < n + 1 := by
            have hk := (Finset.mem_Icc.mp k.2).1
            omega
          phasePoly (n + 1 - k.1)

/-- Explicit unfolding lemma for `phasePoly 0`. -/
@[simp, grind =]
theorem phasePoly_zero : phasePoly 0 = Polynomial.X := by
  with_unfolding_all rfl

/-- Exact polynomial recurrence for `phasePoly n` when `n ≥ 1`. -/
theorem phasePoly_succ_eq (n : ℕ) :
    phasePoly (n + 1) =
      Polynomial.C ((n : ℤ) + 2) * pochhammerQuotEven (n + 1) -
        ∑ k ∈ Finset.Icc 1 (n + 1), pochhammerQuotOdd k * phasePoly (n + 1 - k) := by
  conv_lhs => rw [phasePoly]
  congr 1
  exact Finset.sum_attach (Finset.Icc 1 (n + 1)) fun k ↦ pochhammerQuotOdd k * phasePoly (n + 1 - k)

/-- Exact polynomial recurrence for `phasePoly n` for `1 ≤ n`. -/
theorem phasePoly_rec {n : ℕ} (hn : 1 ≤ n) :
    phasePoly n =
      Polynomial.C ((n : ℤ) + 1) * pochhammerQuotEven n -
        ∑ k ∈ Finset.Icc 1 n, pochhammerQuotOdd k * phasePoly (n - k) := by
  cases n with
  | zero => omega
  | succ m =>
    have hc : ((m + 1 : ℕ) : ℤ) + 1 = (m : ℤ) + 2 := by omega
    rw [hc]
    exact phasePoly_succ_eq m

/-- The real phase asymptotic coefficient `t_n(x)`. -/
noncomputable def phaseCoeff (n : ℕ) (x : ℝ) : ℝ :=
  Polynomial.aeval x (phasePoly n)

/-- Explicit unfolding lemma for `phaseCoeff`. -/
theorem phaseCoeff_def (n : ℕ) (x : ℝ) :
    phaseCoeff n x = Polynomial.aeval x (phasePoly n) := by
  with_unfolding_all rfl

@[simp, grind =]
theorem phaseCoeff_zero (x : ℝ) : phaseCoeff 0 x = x := by
  simp [phaseCoeff_def]

private theorem pochhammerQuotOdd_aeval_real {k : ℕ} {x : ℝ} (hx : 0 < x) :
    Polynomial.aeval x (pochhammerQuotOdd k) =
      (ascPochhammer ℝ (2 * k + 1)).eval x / ((k : ℝ) + x) := by
  have hden : (k : ℝ) + x ≠ 0 := by positivity
  refine eq_div_of_mul_eq hden ?_
  have h := congrArg (Polynomial.aeval x) (pochhammerQuotOdd_mul_X_add k)
  simp only [map_mul, map_add, aeval_X, map_natCast] at h
  rw [add_comm x (k : ℝ)] at h
  simpa [aeval_def, ← ascPochhammer_eval₂] using h

private theorem pochhammerQuotEven_aeval_real {n : ℕ} {x : ℝ} (hx : 0 < x) :
    Polynomial.aeval x (pochhammerQuotEven n) =
      (ascPochhammer ℝ (2 * n + 2)).eval x / ((n : ℝ) + x + 1) := by
  have hden : (n : ℝ) + x + 1 ≠ 0 := by positivity
  refine eq_div_of_mul_eq hden ?_
  have h := congrArg (Polynomial.aeval x) (pochhammerQuotEven_mul_X_add n)
  simp only [map_mul, map_add, aeval_X, map_natCast, map_one] at h
  rw [show (x + ((n : ℝ) + 1)) = (n : ℝ) + x + 1 by ring] at h
  simpa [aeval_def, ← ascPochhammer_eval₂] using h

/-- Exact real recurrence for `phaseCoeff` (`paper.tex:623`). -/
theorem phaseCoeff_rec {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx : 0 < x) :
    phaseCoeff n x =
      ((n : ℝ) + 1) / ((n : ℝ) + x + 1) * (ascPochhammer ℝ (2 * n + 2)).eval x -
        ∑ k ∈ Finset.Icc 1 n,
          (ascPochhammer ℝ (2 * k + 1)).eval x / ((k : ℝ) + x) * phaseCoeff (n - k) x := by
  rw [phaseCoeff_def, phasePoly_rec hn, map_sub, map_mul, map_sum, aeval_C, eq_intCast]
  simp only [Int.cast_add, Int.cast_natCast, Int.cast_one, map_mul]
  rw [pochhammerQuotEven_aeval_real hx, mul_div_assoc', mul_comm ((n : ℝ) + 1)]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [pochhammerQuotOdd_aeval_real hx, phaseCoeff_def]

private theorem monic_and_natDegree_phasePoly (n : ℕ) :
    (phasePoly n).Monic ∧ (phasePoly n).natDegree = 2 * n + 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [monic_X, natDegree_X]
    | succ m =>
      rw [phasePoly_rec (Nat.succ_pos m)]
      set A := Polynomial.C (((m + 1 : ℕ) : ℤ) + 1) * pochhammerQuotEven (m + 1)
      set B := ∑ k ∈ Finset.Icc 1 (m + 1), pochhammerQuotOdd k * phasePoly (m + 1 - k)
      have hterm : ∀ k ∈ Finset.Icc 1 (m + 1),
          (pochhammerQuotOdd k * phasePoly (m + 1 - k)).Monic ∧
            (pochhammerQuotOdd k * phasePoly (m + 1 - k)).natDegree = 2 * (m + 1) + 1 := by
        intro k hk
        obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
        obtain ⟨hm_sub, hd_sub⟩ := ih (m + 1 - k) (by omega)
        refine ⟨(monic_pochhammerQuotOdd k).mul hm_sub, ?_⟩
        rw [(monic_pochhammerQuotOdd k).natDegree_mul hm_sub, natDegree_pochhammerQuotOdd, hd_sub]
        omega
      have hdegA : A.natDegree = 2 * (m + 1) + 1 := by
        rw [natDegree_C_mul_of_mul_ne_zero
          (by rw [(monic_pochhammerQuotEven _).leadingCoeff]; omega)]
        exact natDegree_pochhammerQuotEven (m + 1)
      have hlcA : A.leadingCoeff = ((m + 1 : ℕ) : ℤ) + 1 :=
        (monic_pochhammerQuotEven (m + 1)).leadingCoeff_C_mul _
      have hdegB_le : B.natDegree ≤ 2 * (m + 1) + 1 :=
        natDegree_sum_le_of_forall_le _ _ fun k hk ↦ (hterm k hk).2.le
      have hcoeffB : B.coeff (2 * (m + 1) + 1) = (m : ℤ) + 1 := by
        rw [finsetSum_coeff]
        have hsum : ∑ k ∈ Finset.Icc 1 (m + 1),
            (pochhammerQuotOdd k * phasePoly (m + 1 - k)).coeff (2 * (m + 1) + 1) =
            ∑ _k ∈ Finset.Icc 1 (m + 1), (1 : ℤ) :=
          Finset.sum_congr rfl fun k hk ↦ by
            rw [← (hterm k hk).2, (hterm k hk).1.coeff_natDegree]
        rw [hsum, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul, mul_one]; omega
      have hcoeff_sub : (A - B).coeff (2 * (m + 1) + 1) = 1 := by
        rw [coeff_sub, ← hdegA, coeff_natDegree, hlcA, hdegA, hcoeffB]; push_cast; ring
      have hdeg_le : (A - B).natDegree ≤ 2 * (m + 1) + 1 := by
        simpa only [max_self] using natDegree_sub_le_of_le hdegA.le hdegB_le
      exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hdeg_le hcoeff_sub,
        natDegree_eq_of_le_of_coeff_ne_zero hdeg_le (by rw [hcoeff_sub]; exact one_ne_zero)⟩

theorem monic_phasePoly (n : ℕ) : (phasePoly n).Monic :=
  (monic_and_natDegree_phasePoly n).1

theorem natDegree_phasePoly (n : ℕ) : (phasePoly n).natDegree = 2 * n + 1 :=
  (monic_and_natDegree_phasePoly n).2

@[simp]
theorem coeff_zero_phasePoly (n : ℕ) : (phasePoly n).coeff 0 = 0 := by
  have hzero_asc : ∀ {m : ℕ}, 1 ≤ m → (ascPochhammer ℤ m).eval 0 = 0 := by
    intro m hm
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [ascPochhammer_succ_left, eval_mul, eval_X, zero_mul]
  cases n with
  | zero => simp
  | succ m =>
    rw [phasePoly_rec (Nat.succ_pos m), coeff_sub, coeff_C_mul, finsetSum_coeff,
      coeff_zero_eq_eval_zero]
    have heven : (pochhammerQuotEven (m + 1)).eval 0 = 0 := by
      rw [pochhammerQuotEven_def, eval_mul, hzero_asc (Nat.succ_pos _), zero_mul]
    rw [heven, mul_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun k hk ↦ ?_
    have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
    rw [coeff_zero_eq_eval_zero, eval_mul, pochhammerQuotOdd_def, eval_mul, hzero_asc hk1,
      zero_mul, zero_mul]

theorem X_dvd_phasePoly (n : ℕ) : Polynomial.X ∣ phasePoly n :=
  Polynomial.X_dvd_iff.mpr (coeff_zero_phasePoly n)

end PhasePoly

/-! ### 3. Formal power series derivation of `t_n(x)` (`paper.tex:615-626`) -/

section FormalSeries

/-- The formal power series in `Y = z⁻²` representing `(x)_{2n+1}/(x+n)` in `M²(a, z)`. -/
noncomputable def modulusSqSeries : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n ↦ (-1 : Polynomial ℤ) ^ n * pochhammerQuotOdd n

/-- Explicit unfolding lemma for `modulusSqSeries`. -/
theorem modulusSqSeries_def :
    modulusSqSeries = PowerSeries.mk fun n ↦ (-1 : Polynomial ℤ) ^ n * pochhammerQuotOdd n := by
  with_unfolding_all rfl

@[simp, grind =]
theorem coeff_modulusSqSeries (n : ℕ) :
    PowerSeries.coeff n modulusSqSeries = (-1 : Polynomial ℤ) ^ n * pochhammerQuotOdd n := by
  rw [modulusSqSeries_def, PowerSeries.coeff_mk]

@[simp, grind =]
theorem constantCoeff_modulusSqSeries : PowerSeries.constantCoeff modulusSqSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_modulusSqSeries]
  simp

/-- The formal power series in `Y = z⁻²` representing
`dφ/dz = 1 + ∑_{n=0}^∞ (-1)^n t_n(x) Y^{n+1}`. -/
noncomputable def phaseDerivSeries : PowerSeries (Polynomial ℤ) :=
  1 + PowerSeries.X * PowerSeries.mk fun n ↦ (-1 : Polynomial ℤ) ^ n * phasePoly n

/-- Explicit unfolding lemma for `phaseDerivSeries`. -/
theorem phaseDerivSeries_def :
    phaseDerivSeries =
      1 + PowerSeries.X * PowerSeries.mk fun n ↦ (-1 : Polynomial ℤ) ^ n * phasePoly n := by
  with_unfolding_all rfl

@[simp, grind =]
theorem constantCoeff_phaseDerivSeries : PowerSeries.constantCoeff phaseDerivSeries = 1 := by
  simp [phaseDerivSeries_def]

@[simp, grind =]
theorem coeff_succ_phaseDerivSeries (n : ℕ) :
    PowerSeries.coeff (n + 1) phaseDerivSeries = (-1 : Polynomial ℤ) ^ n * phasePoly n := by
  rw [phaseDerivSeries_def, map_add, PowerSeries.coeff_one]
  simp [PowerSeries.coeff_succ_X_mul]

/-- The formal power series in `Y = z⁻²` representing
`z^{1-a} f(a, z) = ∑_{n=0}^∞ (-1)^n (x)_{2n} Y^n`. -/
noncomputable def auxFSeries : PowerSeries (Polynomial ℤ) :=
  PowerSeries.mk fun n ↦ (-1 : Polynomial ℤ) ^ n * ascPochhammer ℤ (2 * n)

/-- Explicit unfolding lemma for `auxFSeries`. -/
theorem auxFSeries_def :
    auxFSeries = PowerSeries.mk fun n ↦ (-1 : Polynomial ℤ) ^ n * ascPochhammer ℤ (2 * n) := by
  with_unfolding_all rfl

@[simp, grind =]
theorem coeff_auxFSeries (n : ℕ) :
    PowerSeries.coeff n auxFSeries = (-1 : Polynomial ℤ) ^ n * ascPochhammer ℤ (2 * n) := by
  rw [auxFSeries_def, PowerSeries.coeff_mk]

@[simp, grind =]
theorem constantCoeff_auxFSeries : PowerSeries.constantCoeff auxFSeries = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_auxFSeries]
  simp

private theorem phasePoly_add_sum_eq (n : ℕ) :
    phasePoly n + ∑ k ∈ Finset.Icc 1 n, pochhammerQuotOdd k * phasePoly (n - k) =
      Polynomial.C ((n : ℤ) + 1) * pochhammerQuotEven n := by
  cases n with
  | zero => simp
  | succ m =>
    rw [phasePoly_rec (Nat.succ_pos m)]
    push_cast
    ring

private theorem pochhammerQuotOdd_succ_sub_C_mul_pochhammerQuotEven (n : ℕ) :
    pochhammerQuotOdd (n + 1) - Polynomial.C ((n : ℤ) + 1) * pochhammerQuotEven n =
      ascPochhammer ℤ (2 * n + 2) := by
  have hodd : pochhammerQuotOdd (n + 1) =
      pochhammerQuotEven n * (Polynomial.X + Polynomial.C (2 * (n : ℤ) + 2)) := by
    rw [pochhammerQuotOdd_def, pochhammerQuotEven_def]
    have hc : Polynomial.X + Polynomial.C (((n + 1 : ℕ) : ℤ) + 1) =
        Polynomial.X + Polynomial.C ((n : ℤ) + 2) := by
      rw [Nat.cast_add, Nat.cast_one, add_assoc]; norm_num
    have hshift : Polynomial.X + Polynomial.C ((n : ℤ) + 2) + (n : Polynomial ℤ) =
        Polynomial.X + Polynomial.C (2 * (n : ℤ) + 2) := by
      rw [← Polynomial.C_eq_natCast, add_assoc, ← map_add]; congr 2; ring
    rw [hc, ascPochhammer_succ_right, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp,
      Polynomial.natCast_comp, hshift]; ring
  rw [hodd, (pochhammerQuotEven_mul_X_add n).symm,
    show pochhammerQuotEven n * (Polynomial.X + Polynomial.C (2 * (n : ℤ) + 2)) -
        Polynomial.C ((n : ℤ) + 1) * pochhammerQuotEven n =
      pochhammerQuotEven n *
        ((Polynomial.X + Polynomial.C (2 * (n : ℤ) + 2)) - Polynomial.C ((n : ℤ) + 1)) by ring]
  congr 1; rw [sub_eq_add_neg, add_assoc, ← map_neg, ← map_add]; congr 2; ring

/-- Formal power series identity `M^2(a, z) * dφ/dz(a, z) = f(a, z)` (`paper.tex:617-619`). -/
theorem modulusSqSeries_mul_phaseDerivSeries :
    modulusSqSeries * phaseDerivSeries = auxFSeries := by
  refine PowerSeries.ext fun m ↦ ?_
  cases m with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n =>
    let tail : PowerSeries (Polynomial ℤ) :=
      PowerSeries.mk fun k ↦ (-1 : Polynomial ℤ) ^ k * phasePoly k
    have hsplit : modulusSqSeries * phaseDerivSeries =
        modulusSqSeries + PowerSeries.X * (modulusSqSeries * tail) := by
      rw [phaseDerivSeries_def, mul_add, mul_one, mul_left_comm]
    rw [hsplit, map_add, PowerSeries.coeff_succ_X_mul, coeff_modulusSqSeries,
      PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        PowerSeries.coeff k modulusSqSeries * PowerSeries.coeff (n - k) tail =
          (-1 : Polynomial ℤ) ^ n * (pochhammerQuotOdd k * phasePoly (n - k)) := by
      intro k hk
      have hk_le : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [coeff_modulusSqSeries, PowerSeries.coeff_mk, mul_mul_mul_comm, ← pow_add,
        Nat.add_sub_of_le hk_le]
    have hsum : (∑ k ∈ Finset.range (n + 1),
          PowerSeries.coeff k modulusSqSeries * PowerSeries.coeff (n - k) tail) =
        (-1 : Polynomial ℤ) ^ n *
          (phasePoly n + ∑ k ∈ Finset.Icc 1 n, pochhammerQuotOdd k * phasePoly (n - k)) := by
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
        Finset.sum_range_eq_add_Ico _ (Nat.succ_pos n)]
      have hico : Finset.Ico 1 n.succ = Finset.Icc 1 n := by ext x; simp
      simp only [Nat.sub_zero, pochhammerQuotOdd_zero, one_mul, hico]
    rw [hsum, phasePoly_add_sum_eq, coeff_auxFSeries]
    calc (-1 : Polynomial ℤ) ^ (n + 1) * pochhammerQuotOdd (n + 1) +
          (-1 : Polynomial ℤ) ^ n * (Polynomial.C ((n : ℤ) + 1) * pochhammerQuotEven n)
        = (-1 : Polynomial ℤ) ^ (n + 1) *
            (pochhammerQuotOdd (n + 1) - Polynomial.C ((n : ℤ) + 1) * pochhammerQuotEven n) := by
          rw [pow_succ]; ring
      _ = (-1 : Polynomial ℤ) ^ (n + 1) * ascPochhammer ℤ (2 * (n + 1)) := by
          rw [pochhammerQuotOdd_succ_sub_C_mul_pochhammerQuotEven, show 2 * (n + 1) = 2 * n + 2 by
            ring]

/-- Uniqueness of the formal series `phaseDerivSeries` solving `M^2 * S = auxF`. -/
theorem phaseDerivSeries_unique {S : PowerSeries (Polynomial ℤ)}
    (hS : modulusSqSeries * S = auxFSeries) : S = phaseDerivSeries := by
  have hu : IsUnit modulusSqSeries := PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)
  exact hu.mul_left_cancel (hS.trans modulusSqSeries_mul_phaseDerivSeries.symm)

/-- Equivalence of the formal series equation with the recurrence defining `phasePoly`. -/
theorem eq_phasePoly_of_modulusSqSeries_mul {p : ℕ → Polynomial ℤ}
    (hp : modulusSqSeries *
        (1 + PowerSeries.X * PowerSeries.mk fun n ↦ (-1 : Polynomial ℤ) ^ n * p n) =
      auxFSeries) (n : ℕ) : p n = phasePoly n := by
  have hS := phaseDerivSeries_unique hp
  have hc := congrArg (PowerSeries.coeff (n + 1)) hS
  rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), zero_add,
    PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, coeff_succ_phaseDerivSeries] at hc
  exact ((IsUnit.neg isUnit_one).pow n).mul_left_cancel hc

end FormalSeries

/-! ### 4. Explicit formulas from Table 1 (`paper.tex:628-647`) and positivity for `n ≤ 5` -/

section Table1

private theorem ascPochhammer_two_eq : ascPochhammer ℤ 2 = Polynomial.X * (Polynomial.X + 1) := by
  rw [ascPochhammer_succ_right, ascPochhammer_one]; simp

private theorem ascPochhammer_three_eq :
    ascPochhammer ℤ 3 = Polynomial.X * (Polynomial.X + 1) * (Polynomial.X + 2) := by
  rw [ascPochhammer_succ_right, ascPochhammer_two_eq]; simp

private theorem ascPochhammer_four_eq :
    ascPochhammer ℤ 4 =
      Polynomial.X * (Polynomial.X + 1) * (Polynomial.X + 2) * (Polynomial.X + 3) := by
  rw [ascPochhammer_succ_right, ascPochhammer_three_eq]; simp

private theorem ascPochhammer_five_eq :
    ascPochhammer ℤ 5 =
      Polynomial.X * (Polynomial.X + 1) * (Polynomial.X + 2) * (Polynomial.X + 3) *
        (Polynomial.X + 4) := by
  rw [ascPochhammer_succ_right, ascPochhammer_four_eq]; simp

private theorem ascPochhammer_six_eq :
    ascPochhammer ℤ 6 =
      Polynomial.X * (Polynomial.X + 1) * (Polynomial.X + 2) * (Polynomial.X + 3) *
        (Polynomial.X + 4) * (Polynomial.X + 5) := by
  rw [ascPochhammer_succ_right, ascPochhammer_five_eq]; simp

/-- Explicit formula for `t_1(x)` (`Table 1`, `paper.tex:637`). -/
theorem phasePoly_one :
    phasePoly 1 = Polynomial.X ^ 3 + 6 * Polynomial.X ^ 2 + 6 * Polynomial.X := by
  rw [phasePoly_succ_eq 0, Finset.Icc_self, Finset.sum_singleton, Nat.sub_self, phasePoly_zero]
  simp only [pochhammerQuotEven_def, pochhammerQuotOdd_def]
  norm_num only
  simp only [ascPochhammer_two_eq, ascPochhammer_one, Polynomial.X_comp, map_ofNat]
  ring

/-- Explicit formula for `t_2(x)` (`Table 1`, `paper.tex:638`). -/
theorem phasePoly_two :
    phasePoly 2 =
      Polynomial.X ^ 5 + 20 * Polynomial.X ^ 4 + 110 * Polynomial.X ^ 3 + 210 * Polynomial.X ^ 2 +
        120 * Polynomial.X := by
  rw [phasePoly_succ_eq 1, Finset.sum_Icc_succ_top (by decide), Finset.Icc_self,
    Finset.sum_singleton, phasePoly_zero, phasePoly_one]
  simp only [pochhammerQuotEven_def, pochhammerQuotOdd_def]
  norm_num only
  simp only [ascPochhammer_three_eq, ascPochhammer_two_eq, ascPochhammer_one,
    Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, map_ofNat]
  ring

/-- Explicit formula for `t_3(x)` (`Table 1`, `paper.tex:639`). -/
theorem phasePoly_three :
    phasePoly 3 =
      Polynomial.X ^ 7 + 42 * Polynomial.X ^ 6 + 560 * Polynomial.X ^ 5 +
        3248 * Polynomial.X ^ 4 + 8946 * Polynomial.X ^ 3 + 11256 * Polynomial.X ^ 2 +
        5040 * Polynomial.X := by
  rw [phasePoly_succ_eq 2, Finset.sum_Icc_succ_top (by decide),
    Finset.sum_Icc_succ_top (by decide), Finset.Icc_self, Finset.sum_singleton,
    phasePoly_zero, phasePoly_one, phasePoly_two]
  simp only [pochhammerQuotEven_def, pochhammerQuotOdd_def]
  norm_num only
  simp only [ascPochhammer_four_eq, ascPochhammer_three_eq, ascPochhammer_two_eq,
    ascPochhammer_one, Polynomial.mul_comp, Polynomial.add_comp, Polynomial.X_comp,
    Polynomial.one_comp, Polynomial.ofNat_comp, map_ofNat]
  ring

/-- Explicit formula for `t_4(x)` (`Table 1`, `paper.tex:640-641`). -/
theorem phasePoly_four :
    phasePoly 4 =
      Polynomial.X ^ 9 + 72 * Polynomial.X ^ 8 + 1764 * Polynomial.X ^ 7 +
        20580 * Polynomial.X ^ 6 + 129834 * Polynomial.X ^ 5 + 463050 * Polynomial.X ^ 4 +
        920184 * Polynomial.X ^ 3 + 930960 * Polynomial.X ^ 2 + 362880 * Polynomial.X := by
  rw [phasePoly_succ_eq 3, Finset.sum_Icc_succ_top (by decide),
    Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
    Finset.Icc_self, Finset.sum_singleton, phasePoly_zero, phasePoly_one, phasePoly_two,
    phasePoly_three]
  simp only [pochhammerQuotEven_def, pochhammerQuotOdd_def]
  norm_num only
  simp only [ascPochhammer_five_eq, ascPochhammer_four_eq, ascPochhammer_three_eq,
    ascPochhammer_two_eq, ascPochhammer_one, Polynomial.mul_comp, Polynomial.add_comp,
    Polynomial.X_comp, Polynomial.one_comp, Polynomial.ofNat_comp, map_ofNat]
  ring

/-- Explicit formula for `t_5(x)` (`Table 1`, `paper.tex:642-643`). -/
theorem phasePoly_five :
    phasePoly 5 =
      Polynomial.X ^ 11 + 110 * Polynomial.X ^ 10 + 4290 * Polynomial.X ^ 9 +
        83688 * Polynomial.X ^ 8 + 939774 * Polynomial.X ^ 7 + 6494092 * Polynomial.X ^ 6 +
        28332282 * Polynomial.X ^ 5 + 77504328 * Polynomial.X ^ 4 +
        127178832 * Polynomial.X ^ 3 + 112289760 * Polynomial.X ^ 2 +
        39916800 * Polynomial.X := by
  rw [phasePoly_succ_eq 4, Finset.sum_Icc_succ_top (by decide),
    Finset.sum_Icc_succ_top (by decide), Finset.sum_Icc_succ_top (by decide),
    Finset.sum_Icc_succ_top (by decide), Finset.Icc_self, Finset.sum_singleton,
    phasePoly_zero, phasePoly_one, phasePoly_two, phasePoly_three, phasePoly_four]
  simp only [pochhammerQuotEven_def, pochhammerQuotOdd_def]
  norm_num only
  simp only [ascPochhammer_six_eq, ascPochhammer_five_eq, ascPochhammer_four_eq,
    ascPochhammer_three_eq, ascPochhammer_two_eq, ascPochhammer_one, Polynomial.mul_comp,
    Polynomial.add_comp, Polynomial.X_comp, Polynomial.one_comp, Polynomial.ofNat_comp, map_ofNat]
  ring

/-- All coefficients of `t_n(x)` are nonnegative for `0 ≤ n ≤ 5`. -/
theorem phasePoly_coeff_nonneg_le_five {n : ℕ} (hn : n ≤ 5) (i : ℕ) :
    0 ≤ (phasePoly n).coeff i := by
  rcases n with _ | _ | _ | _ | _ | _ | n
  · simp [coeff_X]; split_ifs <;> norm_num
  · rw [phasePoly_one]; simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_X]; positivity
  · rw [phasePoly_two]; simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_X]; positivity
  · rw [phasePoly_three]; simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_X]; positivity
  · rw [phasePoly_four]; simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_X]; positivity
  · rw [phasePoly_five]; simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_X]; positivity
  · omega

/-- Every coefficient of `x^i` (`1 ≤ i ≤ 2n + 1`) in `t_n(x)` is strictly positive for
`0 ≤ n ≤ 5`. -/
theorem phasePoly_coeff_pos_le_five {n : ℕ} (hn : n ≤ 5) {i : ℕ} (hi1 : 1 ≤ i)
    (hi2 : i ≤ 2 * n + 1) : 0 < (phasePoly n).coeff i := by
  rcases n with _ | _ | _ | _ | _ | _ | n
  · obtain rfl : i = 1 := by omega
    simp
  · rw [phasePoly_one]
    rcases i with _ | _ | _ | _ | i <;>
      first | omega | (simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_X]; norm_num)
  · rw [phasePoly_two]
    rcases i with _ | _ | _ | _ | _ | _ | i <;>
      first | omega | (simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_X]; norm_num)
  · rw [phasePoly_three]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      first | omega | (simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_X]; norm_num)
  · rw [phasePoly_four]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      first | omega | (simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_X]; norm_num)
  · rw [phasePoly_five]
    rcases i with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | i <;>
      first | omega | (simp only [coeff_add, coeff_ofNat_mul, coeff_X_pow, coeff_X]; norm_num)
  · omega

/-- Any monic integer polynomial with nonnegative coefficients takes strictly positive real values
at `x > 0`. -/
theorem phaseCoeff_pos_of_coeff_nonneg {n : ℕ} (h : ∀ i, 0 ≤ (phasePoly n).coeff i)
    {x : ℝ} (hx : 0 < x) : 0 < phaseCoeff n x := by
  rw [phaseCoeff_def, aeval_def, eval₂_eq_sum_range]
  have hmem : (phasePoly n).natDegree ∈ Finset.range ((phasePoly n).natDegree + 1) :=
    Finset.mem_range.mpr (Nat.lt_succ_self _)
  have hle :
      (algebraMap ℤ ℝ ((phasePoly n).coeff (phasePoly n).natDegree)) *
          x ^ (phasePoly n).natDegree ≤
        ∑ i ∈ Finset.range ((phasePoly n).natDegree + 1),
          algebraMap ℤ ℝ ((phasePoly n).coeff i) * x ^ i := by
    refine Finset.single_le_sum (f := fun i ↦
      algebraMap ℤ ℝ ((phasePoly n).coeff i) * x ^ i) (fun i _ ↦ ?_) hmem
    have hi : (0 : ℝ) ≤ ((phasePoly n).coeff i : ℝ) := Int.cast_nonneg (h i)
    exact mul_nonneg (by simpa using hi) (pow_nonneg hx.le i)
  have hlead :
      0 < algebraMap ℤ ℝ ((phasePoly n).coeff (phasePoly n).natDegree) *
        x ^ (phasePoly n).natDegree := by
    rw [(monic_phasePoly n).coeff_natDegree, map_one, one_mul]
    exact pow_pos hx _
  exact lt_of_lt_of_le hlead hle

/-- For `0 ≤ n ≤ 5` and `x > 0`, `t_n(x) > 0`. -/
theorem phaseCoeff_pos_le_five {n : ℕ} (hn : n ≤ 5) {x : ℝ} (hx : 0 < x) :
    0 < phaseCoeff n x :=
  phaseCoeff_pos_of_coeff_nonneg (phasePoly_coeff_nonneg_le_five hn) hx

end Table1

end Papers.arxiv_2412_19174
