module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Wang, Jizheng Huang, Yu Liu,
   "Boundedness of fractional integrals and fractional derivatives on Laguerre Lipschitz
   spaces", arXiv:2408.09165, https://arxiv.org/abs/2408.09165. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2408_09165/README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Forward Differences, Differentiation Identities, and Derivative Bounds

Forward-difference operators and their iterated-integral, differentiation, and power-growth
estimates used for fractional derivatives on Laguerre Lipschitz spaces (`arXiv:2408.09165`).
All results are proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_09165.forwardDiff`: the `k`-th order forward difference
  `Δ_s^k(f, t) = ∑_{j=0}^k C(k, j) (-1)^j f(t + (k - j) s)`.
* `Papers.arxiv_2408_09165.forwardDiff_add_left`,
  `Papers.arxiv_2408_09165.forwardDiff_succ_left`,
  `Papers.arxiv_2408_09165.forwardDiff_succ_right`: composition identities for forward
  differences.
* `Papers.arxiv_2408_09165.iteratedIntervalIntegral`,
  `Papers.arxiv_2408_09165.forwardDiff_eq_iteratedIntervalIntegral`: nested `k`-fold interval
  integral representation of `Δ_s^k(f, t)`.
* `Papers.arxiv_2408_09165.hasDerivAt_forwardDiff_step`,
  `Papers.arxiv_2408_09165.iteratedDeriv_forwardDiff`: differentiation with respect to the
  step size `s` and base point `t`.
* `Papers.arxiv_2408_09165.abs_forwardDiff_le_of_iteratedDeriv_le`: Proposition 4.5
  (`|Δ_s^k(f, t)| ≤ C s^k t^{-k+δ}` from `|f^{(k)}(r)| ≤ C r^{-k+δ}`).

## Source correspondence

* Section 4 (`main.tex:989-1024`): `\label{eq28-1}`
  (`forwardDiff`), Forward-difference Lemma, and
  Proposition 4.5.

## Formalization Notes

None.
-/

public section

noncomputable section

open Finset MeasureTheory Set
open scoped Nat

namespace Papers.arxiv_2408_09165

/-! ### 1. Forward Differences and Basic Algebraic Properties -/

/-- The `k`-th order forward difference of `f` starting at `t` with increment `s`:
`Δ_s^k(f, t) = ∑ j ∈ Finset.range (k + 1), C(k, j) * (-1)^j * f (t + (k - j) * s)`
(`main.tex:990`). -/
def forwardDiff (k : ℕ) (f : ℝ → ℝ) (s t : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (k.choose j : ℝ) * (-1 : ℝ) ^ j * f (t + ((k - j : ℕ) : ℝ) * s)

/-- Definitional unfolding of `forwardDiff`. -/
theorem forwardDiff_def (k : ℕ) (f : ℝ → ℝ) (s t : ℝ) :
    forwardDiff k f s t =
      ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ j * f (t + ((k - j : ℕ) : ℝ) * s) := by
  rfl

/-- Zeroth-order forward difference evaluates `f` at `t`. -/
@[simp]
theorem forwardDiff_zero (f : ℝ → ℝ) (s t : ℝ) : forwardDiff 0 f s t = f t := by
  simp [forwardDiff_def]

/-- First-order forward difference `Δ_s^1(f, t) = f(t + s) - f(t)`. -/
@[simp]
theorem forwardDiff_one (f : ℝ → ℝ) (s t : ℝ) : forwardDiff 1 f s t = f (t + s) - f t := by
  simp [forwardDiff_def, Finset.sum_range_succ]
  ring

/-- Congruence of `forwardDiff` on the sampled grid points `t + j * s` for `j ≤ k`. -/
theorem forwardDiff_congr {k : ℕ} {f g : ℝ → ℝ} {s t : ℝ}
    (h : ∀ j ≤ k, f (t + (j : ℝ) * s) = g (t + (j : ℝ) * s)) :
    forwardDiff k f s t = forwardDiff k g s t := by
  rw [forwardDiff_def, forwardDiff_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [h (k - j) (Nat.sub_le k j)]

/-- Additivity of `forwardDiff` in the function argument. -/
theorem forwardDiff_add (k : ℕ) (f g : ℝ → ℝ) (s t : ℝ) :
    forwardDiff k (fun u ↦ f u + g u) s t = forwardDiff k f s t + forwardDiff k g s t := by
  simp only [forwardDiff_def, mul_add, Finset.sum_add_distrib]

/-- Subtraction of `forwardDiff` in the function argument. -/
theorem forwardDiff_sub (k : ℕ) (f g : ℝ → ℝ) (s t : ℝ) :
    forwardDiff k (fun u ↦ f u - g u) s t = forwardDiff k f s t - forwardDiff k g s t := by
  simp only [forwardDiff_def, mul_sub, Finset.sum_sub_distrib]

/-- Negation of `forwardDiff` in the function argument. -/
theorem forwardDiff_neg (k : ℕ) (f : ℝ → ℝ) (s t : ℝ) :
    forwardDiff k (fun u ↦ -f u) s t = -forwardDiff k f s t := by
  simp only [forwardDiff_def, mul_neg, Finset.sum_neg_distrib]

/-- Scalar homogeneity of `forwardDiff` in the function argument. -/
theorem forwardDiff_const_mul (k : ℕ) (c : ℝ) (f : ℝ → ℝ) (s t : ℝ) :
    forwardDiff k (fun u ↦ c * f u) s t = c * forwardDiff k f s t := by
  simp only [forwardDiff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Finite-sum linearity of `forwardDiff` in the function argument. -/
theorem forwardDiff_sum {ι : Type*} (I : Finset ι) (k : ℕ) (f : ι → ℝ → ℝ) (s t : ℝ) :
    forwardDiff k (fun u ↦ ∑ i ∈ I, f i u) s t = ∑ i ∈ I, forwardDiff k (f i) s t := by
  simp only [forwardDiff_def, Finset.mul_sum]
  exact Finset.sum_comm

/-- Triangle-inequality bound on `|forwardDiff k f s t|`. -/
theorem abs_forwardDiff_le (k : ℕ) (f : ℝ → ℝ) (s t : ℝ) :
    |forwardDiff k f s t| ≤
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * |f (t + ((k - j : ℕ) : ℝ) * s)| := by
  rw [forwardDiff_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans_eq ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow, abs_neg, abs_one,
    one_pow, mul_one]

/-- Uniform grid bound `|Δ_s^k(f, t)| ≤ 2^k M` whenever `|f(t + j s)| ≤ M` for `j ≤ k`. -/
theorem abs_forwardDiff_le_two_pow_mul {k : ℕ} {f : ℝ → ℝ} {s t M : ℝ}
    (hM : ∀ j ≤ k, |f (t + (j : ℝ) * s)| ≤ M) :
    |forwardDiff k f s t| ≤ (2 : ℝ) ^ k * M := by
  refine (abs_forwardDiff_le k f s t).trans ?_
  calc ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * |f (t + ((k - j : ℕ) : ℝ) * s)|
      ≤ ∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ) * M := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hM (k - j) (Nat.sub_le k j)) (Nat.cast_nonneg _)
    _ = (∑ j ∈ Finset.range (k + 1), (k.choose j : ℝ)) * M := (Finset.sum_mul _ _ _).symm
    _ = (2 : ℝ) ^ k * M := by
        congr 1
        exact_mod_cast Nat.sum_range_choose k

/-! ### 2. Composition Identities (`Forward-difference Lemma (i)`) -/

/-- Step recurrence `Δ_s^{k+1}(f, t) = Δ_s^k(f, t + s) - Δ_s^k(f, t)`. -/
theorem forwardDiff_succ_eq_sub (k : ℕ) (f : ℝ → ℝ) (s t : ℝ) :
    forwardDiff (k + 1) f s t = forwardDiff k f s (t + s) - forwardDiff k f s t := by
  have hL : forwardDiff (k + 1) f s t =
      (∑ i ∈ Finset.range k,
        ((k + 1).choose (i + 1) : ℝ) * (-1 : ℝ) ^ (i + 1) *
          f (t + ((k - i : ℕ) : ℝ) * s)) +
        f (t + ((k + 1 : ℕ) : ℝ) * s) + (-1 : ℝ) ^ (k + 1) * f t := by
    rw [forwardDiff_def, Finset.sum_range_succ, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, one_mul,
      Nat.sub_self, Nat.cast_zero, zero_mul, add_zero, Nat.sub_zero]
    congr 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Nat.succ_sub_succ_eq_sub]
  have hR1 : forwardDiff k f s (t + s) =
      (∑ i ∈ Finset.range k,
        (k.choose (i + 1) : ℝ) * (-1 : ℝ) ^ (i + 1) *
          f (t + ((k - i : ℕ) : ℝ) * s)) +
        f (t + ((k + 1 : ℕ) : ℝ) * s) := by
    rw [forwardDiff_def, Finset.sum_range_succ']
    simp only [Nat.choose_zero_right, Nat.cast_one, pow_zero, one_mul, Nat.sub_zero]
    congr 1
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hik : i + 1 ≤ k := Finset.mem_range.mp hi
      have hsub : k - (i + 1) + 1 = k - i := by omega
      have harg : t + s + ((k - (i + 1) : ℕ) : ℝ) * s = t + ((k - i : ℕ) : ℝ) * s := by
        rw [← hsub, Nat.cast_add, Nat.cast_one]
        ring
      rw [harg]
    · have harg : t + s + (k : ℝ) * s = t + ((k + 1 : ℕ) : ℝ) * s := by
        rw [Nat.cast_add, Nat.cast_one]
        ring
      rw [harg]
  have hR2 : forwardDiff k f s t =
      (∑ i ∈ Finset.range k,
        (k.choose i : ℝ) * (-1 : ℝ) ^ i * f (t + ((k - i : ℕ) : ℝ) * s)) +
        (-1 : ℝ) ^ k * f t := by
    rw [forwardDiff_def, Finset.sum_range_succ]
    simp
  have hmid : (∑ i ∈ Finset.range k,
      ((k + 1).choose (i + 1) : ℝ) * (-1 : ℝ) ^ (i + 1) *
        f (t + ((k - i : ℕ) : ℝ) * s)) =
      (∑ i ∈ Finset.range k,
        (k.choose (i + 1) : ℝ) * (-1 : ℝ) ^ (i + 1) *
          f (t + ((k - i : ℕ) : ℝ) * s)) -
      (∑ i ∈ Finset.range k,
        (k.choose i : ℝ) * (-1 : ℝ) ^ i * f (t + ((k - i : ℕ) : ℝ) * s)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Nat.choose_succ_succ', Nat.cast_add, pow_succ]
    ring
  rw [hL, hR1, hR2, hmid, pow_succ]
  ring

/-- Right-outer composition identity `Δ_s^{k+1}(f, t) = Δ_s^1(Δ_s^k(f, ·), t)`. -/
theorem forwardDiff_succ_right (k : ℕ) (f : ℝ → ℝ) (s t : ℝ) :
    forwardDiff (k + 1) f s t = forwardDiff 1 (fun u ↦ forwardDiff k f s u) s t := by
  rw [forwardDiff_one, forwardDiff_succ_eq_sub]

/-- Semigroup composition identity `Δ_s^{m+n}(f, t) = Δ_s^m(Δ_s^n(f, ·), t)`. -/
theorem forwardDiff_add_left :
    ∀ (m n : ℕ) (f : ℝ → ℝ) (s t : ℝ),
      forwardDiff (m + n) f s t = forwardDiff m (fun u ↦ forwardDiff n f s u) s t
  | 0, n, f, s, t => by simp
  | m + 1, n, f, s, t => by
      rw [Nat.add_right_comm m 1 n, forwardDiff_succ_eq_sub,
        forwardDiff_add_left m n f s (t + s), forwardDiff_add_left m n f s t,
        ← forwardDiff_succ_eq_sub]

/-- Left-inner composition identity `Δ_s^{k+1}(f, t) = Δ_s^k(Δ_s^1(f, ·), t)`. -/
theorem forwardDiff_succ_left (k : ℕ) (f : ℝ → ℝ) (s t : ℝ) :
    forwardDiff (k + 1) f s t = forwardDiff k (fun u ↦ forwardDiff 1 f s u) s t :=
  forwardDiff_add_left k 1 f s t

/-- Left composition identity for `1 ≤ k`: `Δ_s^k(f, t) = Δ_s^{k-1}(Δ_s(f, ·), t)`. -/
theorem forwardDiff_eq_comp_left {k : ℕ} (hk : 1 ≤ k) (f : ℝ → ℝ) (s t : ℝ) :
    forwardDiff k f s t = forwardDiff (k - 1) (fun u ↦ forwardDiff 1 f s u) s t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  exact forwardDiff_succ_left m f s t

/-- Right composition identity for `1 ≤ k`: `Δ_s^k(f, t) = Δ_s(Δ_s^{k-1}(f, ·), t)`. -/
theorem forwardDiff_eq_comp_right {k : ℕ} (hk : 1 ≤ k) (f : ℝ → ℝ) (s t : ℝ) :
    forwardDiff k f s t = forwardDiff 1 (fun u ↦ forwardDiff (k - 1) f s u) s t := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  exact forwardDiff_succ_right m f s t

/-! ### 3. Differentiation Identities (`Forward-difference Lemma (iii)`) -/

private lemma nat_choose_mul_sub_eq {k j : ℕ} (hk : 1 ≤ k) :
    k.choose j * (k - j) = k * (k - 1).choose j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  simpa [Nat.mul_comm] using (Nat.choose_mul_succ_eq m j).symm

/-- Differentiability of `r ↦ forwardDiff k f r t` at `s` when `0 ≤ s` and `0 < t + s`
(`main.tex:1007`). -/
theorem hasDerivAt_forwardDiff_step_of_add_pos {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ} {s t : ℝ}
    (hs : 0 ≤ s) (hts : 0 < t + s) (hf : ContDiffOn ℝ 1 f (Set.Ioi 0)) :
    HasDerivAt (fun r ↦ forwardDiff k f r t)
      ((k : ℝ) * forwardDiff (k - 1) (deriv f) s (t + s)) s := by
  have hdiff : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ f x := fun x hx ↦
    (hf.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds hx)
  have hterm : ∀ j ∈ Finset.range (k + 1),
      HasDerivAt (fun r ↦ (k.choose j : ℝ) * (-1 : ℝ) ^ j * f (t + ((k - j : ℕ) : ℝ) * r))
        (if j < k then
          (k.choose j : ℝ) * (-1 : ℝ) ^ j *
            (((k - j : ℕ) : ℝ) * deriv f (t + ((k - j : ℕ) : ℝ) * s))
        else 0) s := by
    intro j hj
    have hjle : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hjk : j < k
    · rw [ite_eq_left_iff.mpr (by intro h; exact absurd hjk h)]
      have hpos : 0 < t + ((k - j : ℕ) : ℝ) * s := by
        have h1 : (1 : ℝ) ≤ ((k - j : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hjk
        nlinarith
      have hdf := (hdiff _ hpos).hasDerivAt
      have hlin : HasDerivAt (fun r ↦ t + ((k - j : ℕ) : ℝ) * r) ((k - j : ℕ) : ℝ) s := by
        simpa using ((hasDerivAt_id s).const_mul ((k - j : ℕ) : ℝ)).const_add t
      exact ((hdf.comp s hlin).const_mul _).congr_deriv (by ring)
    · have hjk_eq : j = k := Nat.le_antisymm hjle (not_lt.mp hjk)
      rw [ite_eq_right_iff.mpr (by intro h; exact absurd h hjk)]
      subst hjk_eq
      simp only [Nat.sub_self, Nat.cast_zero, zero_mul, add_zero]
      exact hasDerivAt_const s _
  have hsum : HasDerivAt (fun r ↦ forwardDiff k f r t)
      (∑ j ∈ Finset.range (k + 1),
        if j < k then
          (k.choose j : ℝ) * (-1 : ℝ) ^ j *
            (((k - j : ℕ) : ℝ) * deriv f (t + ((k - j : ℕ) : ℝ) * s))
        else 0) s := by
    simpa only [forwardDiff_def] using HasDerivAt.fun_sum hterm
  have hsum_eq : (∑ j ∈ Finset.range (k + 1),
      if j < k then
        (k.choose j : ℝ) * (-1 : ℝ) ^ j *
          (((k - j : ℕ) : ℝ) * deriv f (t + ((k - j : ℕ) : ℝ) * s))
      else 0) =
      (k : ℝ) * forwardDiff (k - 1) (deriv f) s (t + s) := by
    rw [Finset.sum_range_succ, ite_eq_right_iff.mpr (by intro h; exact absurd h (lt_irrefl k)),
      add_zero, forwardDiff_def, Nat.sub_add_cancel hk, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    rw [ite_eq_left_iff.mpr (by intro h; exact absurd hjk h)]
    have hch : (k.choose j : ℝ) * ((k - j : ℕ) : ℝ) = (k : ℝ) * ((k - 1).choose j : ℝ) := by
      exact_mod_cast nat_choose_mul_sub_eq hk
    have hsub : k - j = (k - 1 - j) + 1 := by omega
    have harg : t + ((k - j : ℕ) : ℝ) * s = t + s + ((k - 1 - j : ℕ) : ℝ) * s := by
      rw [hsub, Nat.cast_add, Nat.cast_one]
      ring
    rw [harg]
    calc (k.choose j : ℝ) * (-1 : ℝ) ^ j *
          (((k - j : ℕ) : ℝ) * deriv f (t + s + ((k - 1 - j : ℕ) : ℝ) * s))
        = ((k.choose j : ℝ) * ((k - j : ℕ) : ℝ)) * (-1 : ℝ) ^ j *
            deriv f (t + s + ((k - 1 - j : ℕ) : ℝ) * s) := by ring
      _ = ((k : ℝ) * ((k - 1).choose j : ℝ)) * (-1 : ℝ) ^ j *
            deriv f (t + s + ((k - 1 - j : ℕ) : ℝ) * s) := by rw [hch]
      _ = (k : ℝ) * (((k - 1).choose j : ℝ) * (-1 : ℝ) ^ j *
            deriv f (t + s + ((k - 1 - j : ℕ) : ℝ) * s)) := by ring
  rwa [hsum_eq] at hsum

/-- Step-size derivative identity `eq28.2`: for `1 ≤ k`, `0 ≤ t`, `0 < s`,
`∂_s Δ_s^k(f, t) = k Δ_s^{k-1}(f', t + s)`. -/
theorem hasDerivAt_forwardDiff_step {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ} {s t : ℝ}
    (ht : 0 ≤ t) (hs : 0 < s) (hf : ContDiffOn ℝ 1 f (Set.Ioi 0)) :
    HasDerivAt (fun r ↦ forwardDiff k f r t)
      ((k : ℝ) * forwardDiff (k - 1) (deriv f) s (t + s)) s :=
  hasDerivAt_forwardDiff_step_of_add_pos hk hs.le (by linarith) hf

/-- Step-size derivative identity `eq28.2` when `0 < t` and `0 ≤ s`. -/
theorem hasDerivAt_forwardDiff_step_of_pos {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ} {s t : ℝ}
    (ht : 0 < t) (hs : 0 ≤ s) (hf : ContDiffOn ℝ 1 f (Set.Ioi 0)) :
    HasDerivAt (fun r ↦ forwardDiff k f r t)
      ((k : ℝ) * forwardDiff (k - 1) (deriv f) s (t + s)) s :=
  hasDerivAt_forwardDiff_step_of_add_pos hk hs (by linarith) hf

/-- Base-point derivative of `forwardDiff k f s`:
`HasDerivAt (fun u ↦ Δ_s^k(f, u)) (Δ_s^k(f', t)) t`. -/
theorem hasDerivAt_forwardDiff (k : ℕ) {f : ℝ → ℝ} {s t : ℝ}
    (ht : 0 < t) (hs : 0 ≤ s) (hf : ContDiffOn ℝ 1 f (Set.Ioi 0)) :
    HasDerivAt (fun u ↦ forwardDiff k f s u) (forwardDiff k (deriv f) s t) t := by
  have hdiff : ∀ x ∈ Set.Ioi (0 : ℝ), DifferentiableAt ℝ f x := fun x hx ↦
    (hf.differentiableOn one_ne_zero).differentiableAt (isOpen_Ioi.mem_nhds hx)
  have hterm : ∀ j ∈ Finset.range (k + 1),
      HasDerivAt (fun u ↦ (k.choose j : ℝ) * (-1 : ℝ) ^ j * f (u + ((k - j : ℕ) : ℝ) * s))
        ((k.choose j : ℝ) * (-1 : ℝ) ^ j * deriv f (t + ((k - j : ℕ) : ℝ) * s)) t := by
    intro j _
    have hpos : 0 < t + ((k - j : ℕ) : ℝ) * s := by positivity
    have hdf := (hdiff _ hpos).hasDerivAt
    have hadd : HasDerivAt (fun u ↦ u + ((k - j : ℕ) : ℝ) * s) 1 t := by
      simpa using (hasDerivAt_id t).add_const (((k - j : ℕ) : ℝ) * s)
    simpa using (hdf.comp t hadd).const_mul ((k.choose j : ℝ) * (-1 : ℝ) ^ j)
  simpa only [forwardDiff_def] using HasDerivAt.fun_sum hterm

/-- Regularity preservation for `forwardDiff` on `(0, ∞)`. -/
theorem contDiffOn_forwardDiff (k : ℕ) {n : WithTop ℕ∞} {f : ℝ → ℝ} {s : ℝ}
    (hs : 0 ≤ s) (hf : ContDiffOn ℝ n f (Set.Ioi 0)) :
    ContDiffOn ℝ n (fun u ↦ forwardDiff k f s u) (Set.Ioi 0) := by
  have hfun : (fun u ↦ forwardDiff k f s u) =
      fun u ↦ ∑ j ∈ Finset.range (k + 1),
        (k.choose j : ℝ) * (-1 : ℝ) ^ j * f (u + ((k - j : ℕ) : ℝ) * s) := by
    ext u
    exact forwardDiff_def k f s u
  rw [hfun]
  refine ContDiffOn.sum fun j _ ↦ ?_
  refine contDiffOn_const.mul ?_
  refine hf.comp (contDiffOn_id.add contDiffOn_const) fun u hu ↦ ?_
  have hu0 : 0 < u := Set.mem_Ioi.mp hu
  exact Set.mem_Ioi.mpr (by positivity)

/-- Iterated base-point derivative identity (`eq29.1`, `main.tex:1010`):
`∂_t^j Δ_s^k(f, t) = Δ_s^k(f^{(j)}, t)`. -/
theorem iteratedDeriv_forwardDiff {j k : ℕ} {f : ℝ → ℝ} {s t : ℝ}
    (ht : 0 < t) (hs : 0 ≤ s) (hf : ContDiffOn ℝ j f (Set.Ioi 0)) :
    iteratedDeriv j (fun u ↦ forwardDiff k f s u) t =
      forwardDiff k (iteratedDeriv j f) s t := by
  have hfun : (fun u ↦ forwardDiff k f s u) =
      ∑ m ∈ Finset.range (k + 1),
        fun u ↦ (k.choose m : ℝ) * (-1 : ℝ) ^ m * f (u + ((k - m : ℕ) : ℝ) * s) := by
    ext u
    simp [forwardDiff_def]
  have hterm : ∀ m ∈ Finset.range (k + 1),
      ContDiffAt ℝ j
        (fun u ↦ (k.choose m : ℝ) * (-1 : ℝ) ^ m * f (u + ((k - m : ℕ) : ℝ) * s)) t := by
    intro m _
    have hpos : t + ((k - m : ℕ) : ℝ) * s ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by positivity)
    have hfat : ContDiffAt ℝ j f (t + ((k - m : ℕ) : ℝ) * s) :=
      hf.contDiffAt (isOpen_Ioi.mem_nhds hpos)
    exact contDiffAt_const.mul (hfat.comp t (contDiffAt_id.add contDiffAt_const))
  rw [hfun, iteratedDeriv_sum hterm, forwardDiff_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [iteratedDeriv_const_mul_field ((k.choose m : ℝ) * (-1 : ℝ) ^ m)
    (fun u ↦ f (u + ((k - m : ℕ) : ℝ) * s)), iteratedDeriv_comp_add_const]

/-! ### 4. Iterated Integral Representation (`Forward-difference Lemma (ii)`) -/

/-- `k`-fold nested interval integral over `[v, v + s]`:
`(I_s^0 g)(v) = g(v)` and `(I_s^{k+1} g)(v) = ∫ w in v..(v + s), (I_s^k g)(w)`. -/
def iteratedIntervalIntegral (s : ℝ) : ℕ → (ℝ → ℝ) → ℝ → ℝ
  | 0, g, v => g v
  | k + 1, g, v => ∫ w in v..(v + s), iteratedIntervalIntegral s k g w

/-- Definitional unfolding of `iteratedIntervalIntegral`. -/
theorem iteratedIntervalIntegral_def (s : ℝ) (k : ℕ) (g : ℝ → ℝ) (v : ℝ) :
    iteratedIntervalIntegral s k g v =
      match k with
      | 0 => g v
      | k' + 1 => ∫ w in v..(v + s), iteratedIntervalIntegral s k' g w := by
  cases k <;> rfl

/-- Zeroth nested integral returns `g v`. -/
@[simp]
theorem iteratedIntervalIntegral_zero (s : ℝ) (g : ℝ → ℝ) (v : ℝ) :
    iteratedIntervalIntegral s 0 g v = g v := by
  rfl

/-- Successor unfolding of `iteratedIntervalIntegral`. -/
@[simp]
theorem iteratedIntervalIntegral_succ (s : ℝ) (k : ℕ) (g : ℝ → ℝ) (v : ℝ) :
    iteratedIntervalIntegral s (k + 1) g v =
      ∫ w in v..(v + s), iteratedIntervalIntegral s k g w := by
  rfl

/-- Nested `k`-fold interval integral representation of `Δ_s^k(f, t)` (`main.tex:1003`). -/
theorem forwardDiff_eq_iteratedIntervalIntegral :
    ∀ {k : ℕ} {f : ℝ → ℝ} {s t : ℝ},
      0 < t → 0 ≤ s → ContDiffOn ℝ k f (Set.Ioi 0) →
        forwardDiff k f s t = iteratedIntervalIntegral s k (iteratedDeriv k f) t
  | 0, f, s, t, _, _, _ => by simp
  | k + 1, f, s, t, ht, hs, hf => by
      have hf1 : ContDiffOn ℝ 1 f (Set.Ioi 0) :=
        hf.of_le (by norm_cast; omega)
      have hfd : ContDiffOn ℝ k (deriv f) (Set.Ioi 0) :=
        hf.deriv_of_isOpen isOpen_Ioi (by norm_cast)
      have hcont : ContinuousOn (fun w ↦ forwardDiff k (deriv f) s w) (Set.uIcc t (t + s)) := by
        refine (contDiffOn_forwardDiff k hs hfd).continuousOn.mono fun w hw ↦ ?_
        rw [Set.uIcc_of_le (by linarith)] at hw
        exact Set.mem_Ioi.mpr (by linarith [hw.1])
      have hint : IntervalIntegrable (fun w ↦ forwardDiff k (deriv f) s w) volume t (t + s) :=
        hcont.intervalIntegrable
      have hderiv : ∀ w ∈ Set.uIcc t (t + s),
          HasDerivAt (fun u ↦ forwardDiff k f s u) (forwardDiff k (deriv f) s w) w := by
        intro w hw
        rw [Set.uIcc_of_le (by linarith)] at hw
        exact hasDerivAt_forwardDiff k (by linarith [hw.1]) hs hf1
      have hftc : forwardDiff k f s (t + s) - forwardDiff k f s t =
          ∫ w in t..(t + s), forwardDiff k (deriv f) s w :=
        (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint).symm
      rw [forwardDiff_succ_eq_sub, hftc, iteratedIntervalIntegral_succ]
      refine intervalIntegral.integral_congr fun w hw ↦ ?_
      rw [Set.uIcc_of_le (by linarith)] at hw
      have hw0 : 0 < w := by linarith [hw.1]
      rw [forwardDiff_eq_iteratedIntervalIntegral hw0 hs hfd, iteratedDeriv_succ']

/-! ### 5. Power-Growth Estimate (Proposition 4.5, `main.tex:1015-1024`) -/

/-- Uniform bound on `iteratedIntervalIntegral` from a tail bound `|g w| ≤ M` on `[t, ∞)`. -/
theorem abs_iteratedIntervalIntegral_le {s M t : ℝ} (hs : 0 ≤ s) {g : ℝ → ℝ}
    (hM : ∀ w, t ≤ w → |g w| ≤ M) :
    ∀ (m : ℕ) {v : ℝ}, t ≤ v → |iteratedIntervalIntegral s m g v| ≤ M * s ^ m
  | 0, v, hv => by
      simpa using hM v hv
  | m + 1, v, hv => by
      rw [iteratedIntervalIntegral_succ]
      have hle : ∀ w ∈ Set.uIoc v (v + s),
          ‖iteratedIntervalIntegral s m g w‖ ≤ M * s ^ m := by
        intro w hw
        rw [Set.uIoc_of_le (by linarith)] at hw
        rw [Real.norm_eq_abs]
        exact abs_iteratedIntervalIntegral_le hs hM m (by linarith [hw.1])
      have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const hle
      rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : 0 ≤ (v + s) - v)] at hnorm
      calc |∫ w in v..(v + s), iteratedIntervalIntegral s m g w|
          ≤ M * s ^ m * ((v + s) - v) := hnorm
        _ = M * s ^ (m + 1) := by ring

/-- **Proposition 4.5** (`\label{prop3.5}`,
`main.tex:1015-1024`): if `1 ≤ k`, `δ < k`, `0 < s`, `0 < t`, and `|f^{(k)}(r)| ≤ C r^{-k + δ}`
on `(0, ∞)`, then `|Δ_s^k(f, t)| ≤ C s^k t^{-k + δ}`. -/
theorem abs_forwardDiff_le_of_iteratedDeriv_le {k : ℕ} (hk : 1 ≤ k) {f : ℝ → ℝ}
    {δ s t C : ℝ} (hδ : δ < (k : ℝ)) (hs : 0 < s) (ht : 0 < t)
    (hf : ContDiffOn ℝ k f (Set.Ioi 0))
    (hbound : ∀ r ∈ Set.Ioi (0 : ℝ), |iteratedDeriv k f r| ≤ C * r ^ (-(k : ℝ) + δ)) :
    |forwardDiff k f s t| ≤ C * s ^ k * t ^ (-(k : ℝ) + δ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have htpow_pos : 0 < t ^ (-((m + 1 : ℕ) : ℝ) + δ) := Real.rpow_pos_of_pos ht _
  have hC : 0 ≤ C := by
    have h0 := hbound t (Set.mem_Ioi.mpr ht)
    have hnonneg : 0 ≤ C * t ^ (-((m + 1 : ℕ) : ℝ) + δ) := (abs_nonneg _).trans h0
    exact nonneg_of_mul_nonneg_left hnonneg htpow_pos
  have hexp : -((m + 1 : ℕ) : ℝ) + δ ≤ 0 := by linarith
  have htail : ∀ w, t ≤ w →
      |iteratedDeriv (m + 1) f w| ≤ C * t ^ (-((m + 1 : ℕ) : ℝ) + δ) := by
    intro w hw
    have hw0 : 0 < w := lt_of_lt_of_le ht hw
    have h1 := hbound w (Set.mem_Ioi.mpr hw0)
    have h2 : w ^ (-((m + 1 : ℕ) : ℝ) + δ) ≤ t ^ (-((m + 1 : ℕ) : ℝ) + δ) := by
      have hpos_neg : 0 ≤ ((m + 1 : ℕ) : ℝ) - δ := by linarith
      have hpow := Real.rpow_le_rpow ht.le hw hpos_neg
      have hinv := inv_anti₀ (Real.rpow_pos_of_pos ht (((m + 1 : ℕ) : ℝ) - δ)) hpow
      have heq : -((m + 1 : ℕ) : ℝ) + δ = -(((m + 1 : ℕ) : ℝ) - δ) := by ring
      rw [heq, Real.rpow_neg hw0.le, Real.rpow_neg ht.le]
      exact hinv
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC)
  rw [forwardDiff_eq_iteratedIntervalIntegral ht hs.le hf]
  have hint := abs_iteratedIntervalIntegral_le hs.le htail (m + 1) le_rfl
  calc |iteratedIntervalIntegral s (m + 1) (iteratedDeriv (m + 1) f) t|
      ≤ C * t ^ (-((m + 1 : ℕ) : ℝ) + δ) * s ^ (m + 1) := hint
    _ = C * s ^ (m + 1) * t ^ (-((m + 1 : ℕ) : ℝ) + δ) := by ring

end Papers.arxiv_2408_09165
