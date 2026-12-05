module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: TEWODROS AMDEBERHAN, KEN ONO, AJIT SINGH,
   "DERIVATIVES OF THETA FUNCTIONS AS TRACES OF PARTITION EISENSTEIN SERIES", arXiv:2407.08437,
   https://arxiv.org/abs/2407.08437, DOI: https://doi.org/10.1017/nmj.2024.30. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.CycleIndex
public import PaperLib.RingTheory.PowerSeries.LinearODE
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.PowerSeries.Log
public import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.RingTheory.PowerSeries.CharacteristicSeries
import TauCeti.RingTheory.PowerSeries.Log

/-!
# Sinc Bernoulli Exponential Generating Function and Pólya Cycle Index Series

This module formalizes the exponential generating function identity for $\mathrm{sinc}(X)^{-1}$
(using canonical `PowerSeries.sincSeries` from `PaperLib.RingTheory.PowerSeries.LinearODE`)
in terms of even Bernoulli numbers and Pólya's cycle index generating function for the symmetric
groups $\mathfrak{S}_t$.

## Main declarations

- `Papers.arxiv_2407_08437.bernoulliSincExponent`: formal power series
  $-\sum_{k \ge 1} \frac{(-4)^k B_{2k}}{(2k)(2k)!} X^{2k}$.
- `Papers.arxiv_2407_08437.logOf_sincSeries`,
  `Papers.arxiv_2407_08437.sincSeries_mul_exp_bernoulli`: the generating function identity
  $\mathrm{sinc}(X) \cdot \exp\!\left(-\sum_{k \ge 1} \frac{(-4)^k B_{2k}}{(2k)(2k)!}
  X^{2k}\right) = 1$.
- `Papers.arxiv_2407_08437.cos_mul_exp_bernoulli_pair`: the trigonometric-Bernoulli identity
  $\cos(X) \cdot \frac{2X}{\sin(2X)} \cdot \frac{\sin(X)}{X} = 1$ in exponential Bernoulli form.
- `Papers.arxiv_2407_08437.polya_cycle_index_gen_fun`: Pólya's exponential generating function
  $\sum_{t \ge 0} Z(\mathfrak{S}_t)\, y^t = \exp\!\left(\sum_{k \ge 1} x_k \frac{y^k}{k}\right)$.
- `Papers.arxiv_2407_08437.coeff_exp_subst_partition`: coefficient extraction of
  $\exp\!\left(\sum_{k \ge 1} c_k X^k\right)$ as a sum over partitions of $t$.
- `Papers.arxiv_2407_08437.polya_cycle_index_examples`: explicit formulas for
  $Z(\mathfrak{S}_1)$, $Z(\mathfrak{S}_2)$, and $Z(\mathfrak{S}_3)$.

## Source correspondence

- `main.tex` (`arXiv:2407.08437`), Section 3.1 (Equation
  `\eqref{sinc}`), Section 3.2 (Equation `\eqref{CIF}`, Lemma `\ref{PolyaGenFunction}`, and the
  following Example), and Section 3.4 (the double-angle identity used in the proof of
  Theorem `\ref{MainTheorem}` (2)).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_08437

open PowerSeries

section BernoulliSinc

variable (R : Type*) [CommRing R] [Algebra ℚ R]

private lemma sinSeries_eq_sin :
    PowerSeries.sinSeries R = PowerSeries.sin R := by
  ext n
  rw [PowerSeries.coeff_sinSeries, PowerSeries.sin, coeff_mk]
  rcases Nat.even_or_odd n with hn | hn
  · simp [hn, Nat.not_odd_iff_even.mpr hn]
  · simp [hn, Nat.not_even_iff_odd.mpr hn, div_eq_mul_inv]

private lemma X_mul_sincSeries_eq_sin :
    (X : R⟦X⟧) * PowerSeries.sincSeries R = PowerSeries.sin R := by
  rw [PowerSeries.X_mul_sincSeries, sinSeries_eq_sin]

/-- Formal power series exponent
$-\sum_{k \ge 1} \frac{(-4)^k B_{2k}}{(2k)(2k)!} X^{2k}$ appearing in $\mathrm{sinc}(X)^{-1}$. -/
noncomputable def bernoulliSincExponent : R⟦X⟧ :=
  mk fun n ↦
    if Even n ∧ 2 ≤ n then
      -algebraMap ℚ R ((-4 : ℚ) ^ (n / 2) * bernoulli n / ((n : ℚ) * (n.factorial : ℚ)))
    else 0

theorem bernoulliSincExponent_def :
    bernoulliSincExponent R =
      mk fun n ↦
        if Even n ∧ 2 ≤ n then
          -algebraMap ℚ R ((-4 : ℚ) ^ (n / 2) * bernoulli n / ((n : ℚ) * (n.factorial : ℚ)))
        else 0 := by
  rw [bernoulliSincExponent]

@[simp]
theorem coeff_bernoulliSincExponent (n : ℕ) :
    coeff n (bernoulliSincExponent R) =
      if Even n ∧ 2 ≤ n then
        -algebraMap ℚ R ((-4 : ℚ) ^ (n / 2) * bernoulli n / ((n : ℚ) * (n.factorial : ℚ)))
      else 0 := by
  rw [bernoulliSincExponent_def, coeff_mk]

@[simp]
theorem constantCoeff_bernoulliSincExponent :
    constantCoeff (bernoulliSincExponent R) = 0 := by
  rw [← coeff_zero_eq_constantCoeff, coeff_bernoulliSincExponent]
  simp

theorem coeff_two_mul_bernoulliSincExponent {k : ℕ} (hk : 1 ≤ k) :
    coeff (2 * k) (bernoulliSincExponent R) =
      -algebraMap ℚ R ((-4 : ℚ) ^ k * bernoulli (2 * k) /
        ((2 * (k : ℚ)) * ((2 * k).factorial : ℚ))) := by
  rw [coeff_bernoulliSincExponent, ite_eq_left_iff.mpr]
  · have hdiv : 2 * k / 2 = k := Nat.mul_div_right k (by decide)
    rw [hdiv]
    push_cast
    rfl
  · intro hnot
    exact absurd ⟨even_two_mul k, by omega⟩ hnot

theorem coeff_bernoulliSincExponent_of_odd {n : ℕ} (hn : Odd n) :
    coeff n (bernoulliSincExponent R) = 0 := by
  rw [coeff_bernoulliSincExponent, ite_eq_right_iff.mpr]
  intro ⟨heven, _⟩
  exact absurd heven (Nat.not_even_iff_odd.mpr hn)

private theorem sum_range_two_mul_add_two {M : Type*} [AddCommMonoid M] (N : ℕ) (f : ℕ → M) :
    (∑ a ∈ Finset.range (2 * N + 2), f a) =
      (∑ m ∈ Finset.range (N + 1), f (2 * m)) +
        ∑ m ∈ Finset.range (N + 1), f (2 * m + 1) := by
  induction N with
  | zero =>
    simp [Finset.sum_range_succ, add_comm]
  | succ N ih =>
    have hrange : 2 * (N + 1) + 2 = (2 * N + 2) + 2 := by omega
    have hev : 2 * N + 2 = 2 * (N + 1) := by omega
    have hodd : 2 * N + 3 = 2 * (N + 1) + 1 := by omega
    rw [hrange, Finset.sum_range_succ, Finset.sum_range_succ, ih, hev, hodd]
    conv_rhs =>
      rw [Finset.sum_range_succ]
      arg 2
      rw [Finset.sum_range_succ]
    abel

private theorem sum_bernoulli_sin_conv_rat (j : ℕ) :
    (∑ m ∈ Finset.range (j + 1),
      ((-4 : ℚ) ^ m * bernoulli (2 * m) / ((2 * m).factorial : ℚ)) *
        ((-1 : ℚ) ^ (j - m) / ((2 * (j - m) + 1).factorial : ℚ))) =
      (-1 : ℚ) ^ j / ((2 * j).factorial : ℚ) := by
  set h : ℚ⟦X⟧ := rescale (2⁻¹ : ℚ) (exp ℚ)
  set k : ℚ⟦X⟧ := rescale (-2⁻¹ : ℚ) (exp ℚ)
  set B₀ : ℚ⟦X⟧ := bernoulli'PowerSeries ℚ - C (2⁻¹ : ℚ) * X
  have hh_mul : bernoulli'PowerSeries ℚ * (h - k) = X * h := by
    have ha := TauCeti.aHatSeries_mul_sub ℚ
    simp only [Algebra.algebraMap_self, RingHom.id_apply] at ha
    rw [TauCeti.bernoulli'PowerSeries_eq_rescale_exp_mul_aHatSeries, mul_assoc]
    dsimp [h, k]
    rw [ha, mul_comm]
  have hB₀_eq : B₀ * (h - k) = C (2⁻¹ : ℚ) * X * (h + k) := by
    have h2 : (2 : ℚ⟦X⟧) * C (2⁻¹ : ℚ) = 1 := by
      rw [← map_ofNat C 2, ← map_mul]
      norm_num
    have hcancel : (2 : ℚ⟦X⟧) * (C (2⁻¹ : ℚ) * X * k) = X * k := by
      rw [← mul_assoc, ← mul_assoc, h2, one_mul]
    dsimp [B₀]
    linear_combination hh_mul - X * (h - k) * h2 - hcancel
  have hB₀_coeff : ∀ n : ℕ, coeff n B₀ = if Even n then bernoulli n / (n.factorial : ℚ) else 0 := by
    intro n
    dsimp [B₀]
    rw [map_sub, TauCeti.coeff_bernoulli'PowerSeries]
    rcases n with _ | _ | m
    · simp [bernoulli_zero, bernoulli'_zero]
    · simp [bernoulli'_one]
    · have hne : m + 2 ≠ 1 := by omega
      rw [coeff_C_mul, coeff_X, ite_eq_right_iff.mpr (fun h1 ↦ absurd h1 hne), mul_zero,
        sub_zero, Algebra.algebraMap_self, RingHom.id_apply]
      rcases Nat.even_or_odd (m + 2) with hev | hodd
      · rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hev hnot),
          bernoulli_eq_bernoulli'_of_ne_one hne]
      · rw [ite_eq_right_iff.mpr (fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr hodd)),
          bernoulli'_eq_zero_of_odd hodd (by omega), zero_div]
  have hhk_sub : ∀ r : ℕ, coeff (2 * r + 1) (h - k) =
      ((4 : ℚ)⁻¹) ^ r / ((2 * r + 1).factorial : ℚ) := by
    intro r
    dsimp [h, k]
    rw [map_sub, coeff_rescale, coeff_rescale, coeff_exp]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [Odd.neg_pow ⟨r, rfl⟩, neg_mul, sub_neg_eq_add, ← two_mul, pow_succ', ← mul_assoc,
      ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul, pow_mul]
    norm_num
    ring
  have hhk_rhs : coeff (2 * j + 1) (C (2⁻¹ : ℚ) * X * (h + k)) =
      ((4 : ℚ)⁻¹) ^ j / ((2 * j).factorial : ℚ) := by
    dsimp [h, k]
    rw [mul_assoc, coeff_C_mul, coeff_succ_X_mul, map_add, coeff_rescale, coeff_rescale,
      coeff_exp]
    simp only [Algebra.algebraMap_self, RingHom.id_apply]
    rw [Even.neg_pow ⟨j, two_mul j⟩, ← two_mul, ← mul_assoc, inv_mul_cancel₀ (by norm_num),
      one_mul, pow_mul]
    norm_num
    ring
  have hcoeff := congrArg (coeff (2 * j + 1)) hB₀_eq
  rw [coeff_mul, hhk_rhs] at hcoeff
  have hanti : (∑ i ∈ Finset.antidiagonal (2 * j + 1), coeff i.1 B₀ * coeff i.2 (h - k)) =
      ∑ m ∈ Finset.range (j + 1),
        (bernoulli (2 * m) / ((2 * m).factorial : ℚ)) *
          (((4 : ℚ)⁻¹) ^ (j - m) / ((2 * (j - m) + 1).factorial : ℚ)) := by
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ coeff a B₀ * coeff b (h - k)),
      sum_range_two_mul_add_two]
    have hodd_zero : (∑ m ∈ Finset.range (j + 1),
        coeff (2 * m + 1) B₀ * coeff (2 * j + 1 - (2 * m + 1)) (h - k)) = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [hB₀_coeff,
        ite_eq_right_iff.mpr (fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩)),
        zero_mul]
    rw [hodd_zero, add_zero]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hsub : 2 * j + 1 - 2 * m = 2 * (j - m) + 1 := by omega
    rw [hB₀_coeff, ite_eq_left_iff.mpr (fun hnot ↦ absurd (even_two_mul m) hnot), hsub, hhk_sub]
  rw [hanti] at hcoeff
  have hmul4 := congrArg (fun z : ℚ ↦ (-4 : ℚ) ^ j * z) hcoeff
  rw [Finset.mul_sum] at hmul4
  have hlhs : (∑ m ∈ Finset.range (j + 1),
      (-4 : ℚ) ^ j * ((bernoulli (2 * m) / ((2 * m).factorial : ℚ)) *
        (((4 : ℚ)⁻¹) ^ (j - m) / ((2 * (j - m) + 1).factorial : ℚ)))) =
      ∑ m ∈ Finset.range (j + 1),
        ((-4 : ℚ) ^ m * bernoulli (2 * m) / ((2 * m).factorial : ℚ)) *
          ((-1 : ℚ) ^ (j - m) / ((2 * (j - m) + 1).factorial : ℚ)) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mem_range] at hm
    have hj : j = m + (j - m) := (Nat.add_sub_of_le (Nat.lt_succ_iff.mp hm)).symm
    have h4 : (-4 : ℚ) ^ j * ((4 : ℚ)⁻¹) ^ (j - m) = (-4 : ℚ) ^ m * (-1 : ℚ) ^ (j - m) := by
      conv_lhs => rw [hj]
      simp only [Nat.add_sub_cancel_left]
      rw [pow_add, mul_assoc]
      congr 1
      have hneg4 : (-4 : ℚ) = (-1 : ℚ) * 4 := by norm_num
      rw [hneg4, mul_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num), one_pow, mul_one]
    calc (-4 : ℚ) ^ j * ((bernoulli (2 * m) / ((2 * m).factorial : ℚ)) *
          (((4 : ℚ)⁻¹) ^ (j - m) / ((2 * (j - m) + 1).factorial : ℚ)))
        = ((-4 : ℚ) ^ j * ((4 : ℚ)⁻¹) ^ (j - m)) *
            (bernoulli (2 * m) / ((2 * m).factorial : ℚ)) *
            (1 / ((2 * (j - m) + 1).factorial : ℚ)) := by ring
      _ = ((-4 : ℚ) ^ m * (-1 : ℚ) ^ (j - m)) *
            (bernoulli (2 * m) / ((2 * m).factorial : ℚ)) *
            (1 / ((2 * (j - m) + 1).factorial : ℚ)) := by rw [h4]
      _ = ((-4 : ℚ) ^ m * bernoulli (2 * m) / ((2 * m).factorial : ℚ)) *
            ((-1 : ℚ) ^ (j - m) / ((2 * (j - m) + 1).factorial : ℚ)) := by ring
  have hrhs : (-4 : ℚ) ^ j * (((4 : ℚ)⁻¹) ^ j / ((2 * j).factorial : ℚ)) =
      (-1 : ℚ) ^ j / ((2 * j).factorial : ℚ) := by
    have hneg4 : (-4 : ℚ) = (-1 : ℚ) * 4 := by norm_num
    rw [← mul_div_assoc, hneg4, mul_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ (by norm_num),
      one_pow, mul_one]
  rwa [hlhs, hrhs] at hmul4

private noncomputable def bernoulliCotSeries : R⟦X⟧ :=
  mk fun n ↦
    if Even n then
      algebraMap ℚ R ((-4 : ℚ) ^ (n / 2) * bernoulli n / (n.factorial : ℚ))
    else 0

private theorem bernoulliCotSeries_mul_sin :
    bernoulliCotSeries R * PowerSeries.sin R = (X : R⟦X⟧) * PowerSeries.cos R := by
  ext n
  rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have hrhs : coeff (j + j) ((X : R⟦X⟧) * PowerSeries.cos R) = 0 := by
      rcases j with _ | j
      · simp
      · have hidx : j + 1 + (j + 1) = (2 * j + 1) + 1 := by omega
        rw [hidx, coeff_succ_X_mul, PowerSeries.cos, coeff_mk,
          ite_eq_right_iff.mpr (fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr ⟨j, by ring⟩))]
    rw [hrhs, coeff_mul]
    refine Finset.sum_eq_zero fun ij hij ↦ ?_
    rw [Finset.mem_antidiagonal] at hij
    rcases Nat.even_or_odd ij.1 with hev | hodd
    · have hij2_even : Even ij.2 := by
        obtain ⟨a, ha⟩ := hev
        refine ⟨j - a, by omega⟩
      rw [PowerSeries.sin, coeff_mk, ite_eq_left_iff.mpr (fun hnot ↦ absurd hij2_even hnot),
        mul_zero]
    · rw [bernoulliCotSeries, coeff_mk,
        ite_eq_right_iff.mpr (fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr hodd)), zero_mul]
  · rw [coeff_succ_X_mul, PowerSeries.cos, coeff_mk,
      ite_eq_left_iff.mpr (fun hnot ↦ absurd (even_two_mul j) hnot),
      Nat.mul_div_right j (by decide), coeff_mul]
    have hsplit : (∑ ij ∈ Finset.antidiagonal (2 * j + 1),
        coeff ij.1 (bernoulliCotSeries R) * coeff ij.2 (PowerSeries.sin R)) =
        ∑ m ∈ Finset.range (j + 1),
          algebraMap ℚ R (((-4 : ℚ) ^ m * bernoulli (2 * m) / ((2 * m).factorial : ℚ)) *
            ((-1 : ℚ) ^ (j - m) / ((2 * (j - m) + 1).factorial : ℚ))) := by
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun a b ↦ coeff a (bernoulliCotSeries R) * coeff b (PowerSeries.sin R)),
        sum_range_two_mul_add_two]
      have hodd_zero : (∑ m ∈ Finset.range (j + 1),
          coeff (2 * m + 1) (bernoulliCotSeries R) *
            coeff (2 * j + 1 - (2 * m + 1)) (PowerSeries.sin R)) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [bernoulliCotSeries, coeff_mk,
          ite_eq_right_iff.mpr (fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩)),
          zero_mul]
      rw [hodd_zero, add_zero]
      refine Finset.sum_congr rfl fun m hm ↦ ?_
      rw [Finset.mem_range] at hm
      have hsub : 2 * j + 1 - 2 * m = 2 * (j - m) + 1 := by omega
      have hdiv1 : 2 * m / 2 = m := Nat.mul_div_right m (by decide)
      have hdiv2 : (2 * (j - m) + 1) / 2 = j - m := by omega
      rw [bernoulliCotSeries, coeff_mk,
        ite_eq_left_iff.mpr (fun hnot ↦ absurd (even_two_mul m) hnot), hdiv1, hsub,
        PowerSeries.sin, coeff_mk,
        ite_eq_right_iff.mpr (fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr ⟨j - m, rfl⟩)),
        hdiv2, ← map_mul]
    rw [hsplit, ← map_sum, sum_bernoulli_sin_conv_rat]

omit [Algebra ℚ R] in
private theorem mul_X_cancel {f g : R⟦X⟧} (h : (X : R⟦X⟧) * f = (X : R⟦X⟧) * g) : f = g := by
  ext n
  have hn := congrArg (coeff (n + 1)) h
  rwa [coeff_succ_X_mul, coeff_succ_X_mul] at hn

private theorem derivative_sin : d⁄dX (PowerSeries.sin R) = PowerSeries.cos R := by
  ext n
  rw [coeff_derivative, PowerSeries.sin, coeff_mk, PowerSeries.cos, coeff_mk]
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · have hodd : ¬Even (m + m + 1) := Nat.not_even_iff_odd.mpr ⟨m, by omega⟩
    rw [ite_eq_right_iff.mpr (fun hev ↦ absurd hev hodd),
      ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨m, rfl⟩ hnot)]
    have hdiv1 : (m + m + 1) / 2 = m := by omega
    have hdiv2 : (m + m) / 2 = m := by omega
    rw [hdiv1, hdiv2, ← Nat.cast_succ, ← map_natCast (algebraMap ℚ R), ← Algebra.smul_def,
      Algebra.smul_def, ← map_mul]
    congr 1
    have hfact : ((m + m + 1).factorial : ℚ) =
        ((m + m + 1 : ℕ) : ℚ) * ((m + m).factorial : ℚ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfact]
    field_simp [Nat.cast_add_one_ne_zero]
  · have hev : Even (2 * m + 1 + 1) := ⟨m + 1, by omega⟩
    rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hev hnot),
      ite_eq_right_iff.mpr (fun hev' ↦ absurd hev' (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩)),
      zero_mul]

/-- The formal logarithm of $\mathrm{sinc}(X)$ is
$\sum_{k \ge 1} \frac{(-4)^k B_{2k}}{(2k)(2k)!} X^{2k} = -\mathrm{bernoulliSincExponent}$. -/
theorem logOf_sincSeries :
    PowerSeries.logOf (PowerSeries.sincSeries R) = -bernoulliSincExponent R := by
  let s : ℕ → R := fun n ↦
    if Even n ∧ 2 ≤ n then
      algebraMap ℚ R ((-4 : ℚ) ^ (n / 2) * bernoulli n / (n.factorial : ℚ))
    else 0
  have hneg : -bernoulliSincExponent R = mk fun n ↦ (n : ℚ)⁻¹ • s n := by
    ext n
    rw [map_neg, coeff_bernoulliSincExponent, coeff_mk]
    dsimp [s]
    split_ifs with hn
    · have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [neg_neg, Algebra.smul_def, ← map_mul]
      congr 1
      field_simp [hn0]
    · simp
  rw [hneg, PowerSeries.logOf_eq_mk_iff (PowerSeries.constantCoeff_sincSeries R) s]
  have hcot : bernoulliCotSeries R = 1 + (X : R⟦X⟧) * mk fun n ↦ s (n + 1) := by
    ext n
    cases n with
    | zero =>
      simp [bernoulliCotSeries, bernoulli_zero]
    | succ n =>
      rw [map_add, coeff_one, ite_eq_right_iff.mpr (fun h0 ↦ absurd h0 (Nat.succ_ne_zero n)),
        zero_add, coeff_succ_X_mul, coeff_mk, bernoulliCotSeries, coeff_mk]
      dsimp [s]
      by_cases hev : Even (n + 1)
      · have hle : 2 ≤ n + 1 := by
          obtain ⟨k, hk⟩ := hev
          omega
        rw [ite_eq_left_iff.mpr (fun hnot ↦ absurd hev hnot),
          ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨hev, hle⟩ hnot)]
      · rw [ite_eq_right_iff.mpr (fun hev' ↦ absurd hev' hev),
          ite_eq_right_iff.mpr (fun hpair ↦ absurd hpair.1 hev)]
  apply mul_X_cancel
  apply mul_X_cancel
  have hlhs : (X : R⟦X⟧) * ((X : R⟦X⟧) * ((mk fun n ↦ s (n + 1)) *
      PowerSeries.sincSeries R)) = (bernoulliCotSeries R - 1) * PowerSeries.sin R := by
    calc (X : R⟦X⟧) * ((X : R⟦X⟧) * ((mk fun n ↦ s (n + 1)) * PowerSeries.sincSeries R))
        = ((X : R⟦X⟧) * mk fun n ↦ s (n + 1)) * ((X : R⟦X⟧) * PowerSeries.sincSeries R) := by
          ring
      _ = (bernoulliCotSeries R - 1) * PowerSeries.sin R := by
          rw [X_mul_sincSeries_eq_sin, hcot, add_sub_cancel_left]
  have hderiv :
      (X : R⟦X⟧) * d⁄dX (PowerSeries.sincSeries R) + PowerSeries.sincSeries R =
        PowerSeries.cos R := by
    have h := congrArg (d⁄dX) (X_mul_sincSeries_eq_sin R)
    rw [derivative_sin, Derivation.leibniz, derivative_X, smul_eq_mul, smul_eq_mul,
      mul_one] at h
    exact h
  have hrhs : (X : R⟦X⟧) * ((X : R⟦X⟧) * d⁄dX (PowerSeries.sincSeries R)) =
      (X : R⟦X⟧) * PowerSeries.cos R - PowerSeries.sin R := by
    calc (X : R⟦X⟧) * ((X : R⟦X⟧) * d⁄dX (PowerSeries.sincSeries R))
        = (X : R⟦X⟧) * ((X : R⟦X⟧) * d⁄dX (PowerSeries.sincSeries R) +
            PowerSeries.sincSeries R) - (X : R⟦X⟧) * PowerSeries.sincSeries R := by ring
      _ = (X : R⟦X⟧) * PowerSeries.cos R - PowerSeries.sin R := by
          rw [hderiv, X_mul_sincSeries_eq_sin]
  rw [hlhs, hrhs, sub_mul, one_mul, bernoulliCotSeries_mul_sin]

/-- Exponential representation
$\mathrm{sinc}(X) = \exp\!\left(\sum_{k \ge 1} \frac{(-4)^k B_{2k}}{(2k)(2k)!} X^{2k}\right)$. -/
theorem sincSeries_eq_exp_neg_bernoulli :
    PowerSeries.sincSeries R = (PowerSeries.exp R).subst (-bernoulliSincExponent R) := by
  rw [← logOf_sincSeries, PowerSeries.subst_exp_logOf (PowerSeries.constantCoeff_sincSeries R)]

/-- Equation `\eqref{sinc}` of `arXiv:2407.08437`:
$\mathrm{sinc}(X) \cdot \exp\!\left(-\sum_{k \ge 1} \frac{(-4)^k B_{2k}}{(2k)(2k)!} X^{2k}\right)
= 1$. -/
theorem sincSeries_mul_exp_bernoulli :
    PowerSeries.sincSeries R * (PowerSeries.exp R).subst (bernoulliSincExponent R) = 1 := by
  have hb0 : constantCoeff (bernoulliSincExponent R) = 0 :=
    constantCoeff_bernoulliSincExponent R
  have hcc1 : constantCoeff
      (PowerSeries.sincSeries R * (PowerSeries.exp R).subst (bernoulliSincExponent R)) = 1 := by
    rw [map_mul, PowerSeries.constantCoeff_sincSeries, PowerSeries.constantCoeff_subst_exp hb0,
      mul_one]
  rw [← PowerSeries.logOf_inj hcc1 (map_one constantCoeff),
    PowerSeries.logOf_mul (PowerSeries.constantCoeff_sincSeries R)
      (PowerSeries.constantCoeff_subst_exp hb0),
    logOf_sincSeries, PowerSeries.logOf_subst_exp hb0, neg_add_cancel, PowerSeries.logOf_one]

/-- Equivalent form $\sin(X) \cdot \exp\!\left(-\sum_{k \ge 1}
\frac{(-4)^k B_{2k}}{(2k)(2k)!} X^{2k}\right) = X$. -/
theorem sin_mul_exp_bernoulli_eq_X :
    PowerSeries.sin R * (PowerSeries.exp R).subst (bernoulliSincExponent R) = (X : R⟦X⟧) := by
  rw [← X_mul_sincSeries_eq_sin, mul_assoc, sincSeries_mul_exp_bernoulli, mul_one]

/-- Equivalent form $X \cdot \exp\!\left(\sum_{k \ge 1}
\frac{(-4)^k B_{2k}}{(2k)(2k)!} X^{2k}\right) = \sin(X)$. -/
theorem X_mul_exp_neg_bernoulli_eq_sin :
    (X : R⟦X⟧) * (PowerSeries.exp R).subst (-bernoulliSincExponent R) = PowerSeries.sin R := by
  rw [← sincSeries_eq_exp_neg_bernoulli, X_mul_sincSeries_eq_sin]

private theorem rescale_subst_exp (c : R) {g : R⟦X⟧} (hg : constantCoeff g = 0) :
    PowerSeries.rescale c ((PowerSeries.exp R).subst g) =
      (PowerSeries.exp R).subst (PowerSeries.rescale c g) := by
  have hc : HasSubst (c • (X : R⟦X⟧)) := HasSubst.of_constantCoeff_zero' (by simp)
  have hg' : HasSubst g := HasSubst.of_constantCoeff_zero' hg
  rw [PowerSeries.rescale_eq_subst, PowerSeries.subst_comp_subst_apply hg' hc,
    ← PowerSeries.rescale_eq_subst]

omit [Algebra ℚ R] in
private theorem C_two_mul_X : C (2 : R) * (X : R⟦X⟧) = (2 : R) • (X : R⟦X⟧) := by
  ext n
  simp [smul_eq_mul]

/-- Rescaled $2X$ version:
$\sin(2X) \cdot \exp\!\left(-\sum_{k \ge 1} \frac{(-4)^k B_{2k}}{(2k)(2k)!} (2X)^{2k}\right)
= 2X$. -/
theorem rescale_two_sin_mul_exp_bernoulli_eq_two_X :
    PowerSeries.rescale (2 : R) (PowerSeries.sin R) *
      (PowerSeries.exp R).subst (PowerSeries.rescale (2 : R) (bernoulliSincExponent R)) =
      (2 : R) • (X : R⟦X⟧) := by
  have h := congrArg (PowerSeries.rescale (2 : R)) (sin_mul_exp_bernoulli_eq_X R)
  rw [map_mul, rescale_X, rescale_subst_exp R 2 (constantCoeff_bernoulliSincExponent R),
    C_two_mul_X] at h
  exact h

/-- Rescaled $2X$ exponential form:
$2X \cdot \exp\!\left(\sum_{k \ge 1} \frac{(-4)^k B_{2k}}{(2k)(2k)!} (2X)^{2k}\right)
= \sin(2X)$. -/
theorem rescale_two_X_mul_exp_neg_bernoulli_eq_sin :
    (2 : R) • (X : R⟦X⟧) *
      (PowerSeries.exp R).subst (-PowerSeries.rescale (2 : R) (bernoulliSincExponent R)) =
      PowerSeries.rescale (2 : R) (PowerSeries.sin R) := by
  have h := congrArg (PowerSeries.rescale (2 : R)) (X_mul_exp_neg_bernoulli_eq_sin R)
  have h0 : constantCoeff (-bernoulliSincExponent R) = 0 := by
    rw [map_neg, constantCoeff_bernoulliSincExponent, neg_zero]
  rw [map_mul, rescale_X, rescale_subst_exp R 2 h0, map_neg, C_two_mul_X] at h
  exact h

private theorem odd_choose_sum_rat (k : ℕ) :
    2 * (∑ m ∈ Finset.range (k + 1), ((2 * k + 1).choose (2 * m + 1) : ℚ)) =
      (2 : ℚ) ^ (2 * k + 1) := by
  have hpos := Nat.sum_range_choose (2 * k + 1)
  have halt : (∑ i ∈ Finset.range (2 * k + 2), (-1 : ℤ) ^ i * ((2 * k + 1).choose i : ℤ)) = 0 := by
    have h := add_pow (-1 : ℤ) (1 : ℤ) (2 * k + 1)
    simp only [neg_add_cancel, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      not_false_eq_true, zero_pow, one_pow, mul_one] at h
    exact h.symm
  have hpos_int : (∑ i ∈ Finset.range (2 * k + 2), ((2 * k + 1).choose i : ℤ)) =
      (2 : ℤ) ^ (2 * k + 1) := by
    exact_mod_cast hpos
  have hdiff : (∑ i ∈ Finset.range (2 * k + 2),
      (1 - (-1 : ℤ) ^ i) * ((2 * k + 1).choose i : ℤ)) = (2 : ℤ) ^ (2 * k + 1) := by
    simp only [sub_mul, one_mul, Finset.sum_sub_distrib, hpos_int, halt, sub_zero]
  rw [sum_range_two_mul_add_two] at hdiff
  have hev_zero : (∑ m ∈ Finset.range (k + 1),
      (1 - (-1 : ℤ) ^ (2 * m)) * ((2 * k + 1).choose (2 * m) : ℤ)) = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [Even.neg_pow ⟨m, two_mul m⟩, one_pow, sub_self, zero_mul]
  have hodd_sum : (∑ m ∈ Finset.range (k + 1),
      (1 - (-1 : ℤ) ^ (2 * m + 1)) * ((2 * k + 1).choose (2 * m + 1) : ℤ)) =
      2 * ∑ m ∈ Finset.range (k + 1), ((2 * k + 1).choose (2 * m + 1) : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Odd.neg_pow ⟨m, rfl⟩]
    ring
  rw [hev_zero, zero_add, hodd_sum] at hdiff
  exact_mod_cast hdiff

/-- Formal power series double-angle identity $\sin(2X) = 2 \sin(X) \cos(X)$. -/
theorem rescale_two_sin :
    PowerSeries.rescale (2 : R) (PowerSeries.sin R) =
      (2 : R) • (PowerSeries.sin R * PowerSeries.cos R) := by
  have hrat : PowerSeries.rescale (2 : ℚ) (PowerSeries.sin ℚ) =
      (2 : ℚ) • (PowerSeries.sin ℚ * PowerSeries.cos ℚ) := by
    ext n
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hzero : (∑ ij ∈ Finset.antidiagonal (k + k),
          coeff ij.1 (PowerSeries.sin ℚ) * coeff ij.2 (PowerSeries.cos ℚ)) = 0 := by
        refine Finset.sum_eq_zero fun ij hij ↦ ?_
        rw [Finset.mem_antidiagonal] at hij
        rcases Nat.even_or_odd ij.1 with hev | hodd
        · rw [PowerSeries.sin, coeff_mk, ite_eq_left_iff.mpr (fun hnot ↦ absurd hev hnot),
            zero_mul]
        · have hij2_odd : Odd ij.2 := by
            obtain ⟨a, ha⟩ := hodd
            refine ⟨k - a - 1, by omega⟩
          rw [PowerSeries.cos, coeff_mk,
            ite_eq_right_iff.mpr (fun hev' ↦ absurd hev' (Nat.not_even_iff_odd.mpr hij2_odd)),
            mul_zero]
      rw [coeff_rescale, coeff_smul, coeff_mul, hzero, smul_zero, PowerSeries.sin, coeff_mk,
        ite_eq_left_iff.mpr (fun hnot ↦ absurd ⟨k, rfl⟩ hnot), mul_zero]
    · rw [coeff_rescale, coeff_smul, smul_eq_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ
          (fun a b ↦ coeff a (PowerSeries.sin ℚ) * coeff b (PowerSeries.cos ℚ)),
        sum_range_two_mul_add_two]
      have hev_zero : (∑ m ∈ Finset.range (k + 1),
          coeff (2 * m) (PowerSeries.sin ℚ) *
            coeff (2 * k + 1 - 2 * m) (PowerSeries.cos ℚ)) = 0 := by
        refine Finset.sum_eq_zero fun m _ ↦ ?_
        rw [PowerSeries.sin, coeff_mk,
          ite_eq_left_iff.mpr (fun hnot ↦ absurd (even_two_mul m) hnot), zero_mul]
      rw [hev_zero, zero_add]
      have hodd_terms : (∑ m ∈ Finset.range (k + 1),
          coeff (2 * m + 1) (PowerSeries.sin ℚ) *
            coeff (2 * k + 1 - (2 * m + 1)) (PowerSeries.cos ℚ)) =
          ∑ m ∈ Finset.range (k + 1),
            ((-1 : ℚ) ^ m / ((2 * m + 1).factorial : ℚ)) *
              ((-1 : ℚ) ^ (k - m) / ((2 * (k - m)).factorial : ℚ)) := by
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        have hsub : 2 * k + 1 - (2 * m + 1) = 2 * (k - m) := by omega
        have hdiv1 : (2 * m + 1) / 2 = m := by omega
        have hdiv2 : 2 * (k - m) / 2 = k - m := Nat.mul_div_right (k - m) (by decide)
        rw [PowerSeries.sin, coeff_mk,
          ite_eq_right_iff.mpr (fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr ⟨m, rfl⟩)),
          hdiv1, hsub, PowerSeries.cos, coeff_mk,
          ite_eq_left_iff.mpr (fun hnot ↦ absurd (even_two_mul (k - m)) hnot), hdiv2]
        rfl
      rw [hodd_terms]
      have hchoose : (∑ m ∈ Finset.range (k + 1),
          ((-1 : ℚ) ^ m / ((2 * m + 1).factorial : ℚ)) *
            ((-1 : ℚ) ^ (k - m) / ((2 * (k - m)).factorial : ℚ))) =
          ((-1 : ℚ) ^ k / ((2 * k + 1).factorial : ℚ)) *
            ∑ m ∈ Finset.range (k + 1), ((2 * k + 1).choose (2 * m + 1) : ℚ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        rw [Finset.mem_range] at hm
        have hle : 2 * m + 1 ≤ 2 * k + 1 := by omega
        have hsub : 2 * k + 1 - (2 * m + 1) = 2 * (k - m) := by omega
        have hch : ((2 * k + 1).choose (2 * m + 1) : ℚ) *
            ((2 * m + 1).factorial : ℚ) * ((2 * (k - m)).factorial : ℚ) =
            ((2 * k + 1).factorial : ℚ) := by
          rw [← hsub]
          exact_mod_cast Nat.choose_mul_factorial_mul_factorial hle
        have hpow : (-1 : ℚ) ^ m * (-1 : ℚ) ^ (k - m) = (-1 : ℚ) ^ k := by
          rw [← pow_add, Nat.add_sub_of_le (Nat.lt_succ_iff.mp hm)]
        have hf1 : ((2 * m + 1).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hf2 : ((2 * (k - m)).factorial : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hch_ne : ((2 * k + 1).choose (2 * m + 1) : ℚ) ≠ 0 :=
          Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos hle))
        calc ((-1 : ℚ) ^ m / ((2 * m + 1).factorial : ℚ)) *
              ((-1 : ℚ) ^ (k - m) / ((2 * (k - m)).factorial : ℚ))
            = ((-1 : ℚ) ^ k * ((2 * k + 1).choose (2 * m + 1) : ℚ)) /
                (((2 * k + 1).choose (2 * m + 1) : ℚ) *
                  ((2 * m + 1).factorial : ℚ) * ((2 * (k - m)).factorial : ℚ)) := by
              rw [← hpow]
              field_simp [hf1, hf2, hch_ne]
          _ = ((-1 : ℚ) ^ k / ((2 * k + 1).factorial : ℚ)) *
                ((2 * k + 1).choose (2 * m + 1) : ℚ) := by
              rw [hch]
              ring
      rw [hchoose, ← mul_assoc, mul_comm (2 : ℚ), mul_assoc, odd_choose_sum_rat k,
        PowerSeries.sin, coeff_mk,
        ite_eq_right_iff.mpr (fun hev ↦ absurd hev (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩))]
      have hdiv : (2 * k + 1) / 2 = k := by omega
      rw [hdiv, Algebra.algebraMap_self, RingHom.id_apply]
      ring_nf
  have hmap := congrArg (PowerSeries.map (algebraMap ℚ R)) hrat
  have hrescale_map :
      PowerSeries.map (algebraMap ℚ R) (PowerSeries.rescale (2 : ℚ) (PowerSeries.sin ℚ)) =
        PowerSeries.rescale (2 : R) (PowerSeries.sin R) := by
    ext n
    rw [coeff_map, coeff_rescale, coeff_rescale, ← PowerSeries.map_sin (algebraMap ℚ R), coeff_map,
      map_mul, map_pow, map_ofNat]
  have hsmul_map :
      PowerSeries.map (algebraMap ℚ R) ((2 : ℚ) • (PowerSeries.sin ℚ * PowerSeries.cos ℚ)) =
        (2 : R) • (PowerSeries.sin R * PowerSeries.cos R) := by
    ext n
    rw [coeff_map, coeff_smul, coeff_smul, ← PowerSeries.map_sin (algebraMap ℚ R),
      ← PowerSeries.map_cos (algebraMap ℚ R), ← map_mul, coeff_map,
      smul_eq_mul, map_mul, Algebra.smul_def, map_ofNat, map_ofNat]
  rw [hrescale_map, hsmul_map] at hmap
  exact hmap

/-- Combined trigonometric-Bernoulli identity for $V_{2t}(q)$ (`main.tex` lines 716–720):
$\cos(X) \cdot \exp\!\left(-\sum_{k \ge 1} \frac{(-4)^k B_{2k}}{(2k)(2k)!} (2X)^{2k}\right)
\cdot \exp\!\left(\sum_{k \ge 1} \frac{(-4)^k B_{2k}}{(2k)(2k)!} X^{2k}\right) = 1$. -/
theorem cos_mul_exp_bernoulli_pair :
    PowerSeries.cos R *
      (PowerSeries.exp R).subst (PowerSeries.rescale (2 : R) (bernoulliSincExponent R)) *
      (PowerSeries.exp R).subst (-bernoulliSincExponent R) = 1 := by
  have htwoX : ((2 : R) • (X : R⟦X⟧)) *
      (PowerSeries.cos R *
        (PowerSeries.exp R).subst (PowerSeries.rescale (2 : R) (bernoulliSincExponent R)) *
        (PowerSeries.exp R).subst (-bernoulliSincExponent R)) =
      ((2 : R) • (X : R⟦X⟧)) * 1 := by
    calc ((2 : R) • (X : R⟦X⟧)) *
          (PowerSeries.cos R *
            (PowerSeries.exp R).subst (PowerSeries.rescale (2 : R) (bernoulliSincExponent R)) *
            (PowerSeries.exp R).subst (-bernoulliSincExponent R))
        = (2 : R) • (PowerSeries.cos R *
            ((X : R⟦X⟧) * (PowerSeries.exp R).subst (-bernoulliSincExponent R))) *
            (PowerSeries.exp R).subst (PowerSeries.rescale (2 : R) (bernoulliSincExponent R)) := by
          rw [smul_mul_assoc, smul_mul_assoc]
          congr 1
          ring
      _ = (2 : R) • (PowerSeries.sin R * PowerSeries.cos R) *
            (PowerSeries.exp R).subst (PowerSeries.rescale (2 : R) (bernoulliSincExponent R)) := by
          rw [X_mul_exp_neg_bernoulli_eq_sin, mul_comm (PowerSeries.cos R)]
      _ = PowerSeries.rescale (2 : R) (PowerSeries.sin R) *
            (PowerSeries.exp R).subst (PowerSeries.rescale (2 : R) (bernoulliSincExponent R)) := by
          rw [← rescale_two_sin]
      _ = (2 : R) • (X : R⟦X⟧) := rescale_two_sin_mul_exp_bernoulli_eq_two_X R
      _ = ((2 : R) • (X : R⟦X⟧)) * 1 := by rw [mul_one]
  apply mul_X_cancel
  have h2 : C (algebraMap ℚ R (2⁻¹ : ℚ)) * C (2 : R) = 1 := by
    rw [← map_ofNat (algebraMap ℚ R) 2, ← map_mul, ← map_mul]
    norm_num
  have hassoc : ∀ f : R⟦X⟧,
      (C (algebraMap ℚ R (2⁻¹ : ℚ)) * C (2 : R)) * ((X : R⟦X⟧) * f) =
        C (algebraMap ℚ R (2⁻¹ : ℚ)) * (((2 : R) • (X : R⟦X⟧)) * f) := by
    intro f
    rw [← C_two_mul_X]
    ring
  calc (X : R⟦X⟧) *
        (PowerSeries.cos R *
          (PowerSeries.exp R).subst (PowerSeries.rescale (2 : R) (bernoulliSincExponent R)) *
          (PowerSeries.exp R).subst (-bernoulliSincExponent R))
      = (C (algebraMap ℚ R (2⁻¹ : ℚ)) * C (2 : R)) *
          ((X : R⟦X⟧) *
            (PowerSeries.cos R *
              (PowerSeries.exp R).subst (PowerSeries.rescale (2 : R) (bernoulliSincExponent R)) *
              (PowerSeries.exp R).subst (-bernoulliSincExponent R))) := by
        rw [h2, one_mul]
    _ = C (algebraMap ℚ R (2⁻¹ : ℚ)) *
          (((2 : R) • (X : R⟦X⟧)) *
            (PowerSeries.cos R *
              (PowerSeries.exp R).subst (PowerSeries.rescale (2 : R) (bernoulliSincExponent R)) *
              (PowerSeries.exp R).subst (-bernoulliSincExponent R))) := hassoc _
    _ = C (algebraMap ℚ R (2⁻¹ : ℚ)) * (((2 : R) • (X : R⟦X⟧)) * 1) := by rw [htwoX]
    _ = (C (algebraMap ℚ R (2⁻¹ : ℚ)) * C (2 : R)) * ((X : R⟦X⟧) * 1) := (hassoc 1).symm
    _ = (X : R⟦X⟧) * 1 := by rw [h2, one_mul]

end BernoulliSinc

section PolyaCycleIndex

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Lemma `\ref{PolyaGenFunction}` of `arXiv:2407.08437`: Pólya's exponential generating function
for the cycle index polynomials $Z(\mathfrak{S}_t)$ of symmetric groups,
$\sum_{t \ge 0} Z(\mathfrak{S}_t)\, y^t = \exp\!\left(\sum_{k \ge 1} x_k \frac{y^k}{k}\right)$. -/
theorem polya_cycle_index_gen_fun (x : ℕ → R) :
    PowerSeries.symmCycleIndexSeries x =
      (PowerSeries.exp R).subst
        (PowerSeries.mk fun k ↦ if k = 0 then 0 else algebraMap ℚ R ((k : ℚ)⁻¹) * x k) :=
  PowerSeries.symmCycleIndexSeries_eq_subst_exp x

/-- Coefficient extraction of $\exp\!\left(\sum_{k \ge 1} c_k y^k\right)$ at $y^t$ as a sum over
partitions $\lambda = (1^{m_1}, \dots, t^{m_t}) \vdash t$. -/
theorem coeff_exp_subst_partition (t : ℕ) (c : ℕ → R) :
    PowerSeries.coeff t
        ((PowerSeries.exp R).subst (PowerSeries.mk fun k ↦ if k = 0 then 0 else c k)) =
      ∑ μ : t.Partition, ∏ k ∈ Finset.Icc 1 t,
        algebraMap ℚ R (((TauCeti.partMultiplicity μ k).factorial : ℚ)⁻¹) *
          (c k) ^ TauCeti.partMultiplicity μ k :=
  PowerSeries.coeff_subst_exp_mk_eq_sum_partition t c

/-- Example of Section 3.2 of `arXiv:2407.08437`: explicit formulas for
$Z(\mathfrak{S}_1)$, $Z(\mathfrak{S}_2)$, and $Z(\mathfrak{S}_3)$. -/
theorem polya_cycle_index_examples (x : ℕ → R) :
    Combinatorics.symmCycleIndex 1 x = x 1 ∧
      Combinatorics.symmCycleIndex 2 x = algebraMap ℚ R (1 / 2) * (x 1 ^ 2 + x 2) ∧
      Combinatorics.symmCycleIndex 3 x =
        algebraMap ℚ R (1 / 6) * (x 1 ^ 3 + 3 * x 1 * x 2 + 2 * x 3) :=
  ⟨Combinatorics.symmCycleIndex_one x,
   Combinatorics.symmCycleIndex_two x,
   Combinatorics.symmCycleIndex_three x⟩

end PolyaCycleIndex

end Papers.arxiv_2407_08437

end
