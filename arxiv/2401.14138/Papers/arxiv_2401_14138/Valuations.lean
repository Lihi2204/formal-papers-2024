module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan and Rylan Gajek-Leonard,
   "On the discriminants of truncated logarithmic polynomials", arXiv:2401.14138 (2024-01-25),
   https://arxiv.org/abs/2401.14138. Original paper copyright (c) 2024 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See Papers/arxiv-2401.14138/README.md. -/

public import Papers.arxiv_2401_14138.Discriminant
public import TauCeti.NumberTheory.Padics.PadicValRat
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RingTheory.Polynomial.Resultant.Basic

/-! # Positivity, p-Adic Valuations, and Section 4 Invariants
Eneström–Kakeya root bounds, positivity of `P`, `p`-adic valuation and non-squareness
criteria, and Section 4 properties of `X` and `exceptionalPrimes`.

## Main declarations

* `truncLogPoly_aeval_ne_zero_of_norm_le_one`, `truncLogPoly_eval_neg_one_pos`, `P_pos`,
  `P_ne_zero`, `truncLogPoly_discr_ne_zero`: Eneström–Kakeya bounds and positivity of `P`.
* `padicValNat_lcmUpto`, `padicValRat_discr_truncLogPoly`, `not_isSquare_rat_of_odd_padicValRat`,
  `not_isSquare_rat_of_not_isSquare_zmod`: `p`-adic valuation and non-squareness helpers.
* `X_coe_complex_eq_prod`, `X_ne_zero`, `mem_exceptionalPrimes_iff`: Section 4 invariants. -/

public section

namespace Papers.arxiv_2401_14138

open Finset
open Polynomial hiding X

/-! ### Eneström–Kakeya root bounds and positivity of `P` -/

private theorem re_le_one_of_norm_le_one {z : ℂ} (hz : ‖z‖ ≤ 1) (m : ℕ) : (z ^ m).re ≤ 1 :=
  (Complex.re_le_norm _).trans ((norm_pow z m).le.trans
    ((pow_le_pow_left₀ (norm_nonneg z) hz m).trans (by simp)))

private theorem eq_one_of_norm_le_one_of_re_eq_one {w : ℂ} (hw : ‖w‖ ≤ 1) (hre : w.re = 1) :
    w = 1 := by
  have hnormSq : Complex.normSq w ≤ 1 := by
    rw [Complex.normSq_eq_norm_sq]; nlinarith [norm_nonneg w]
  rw [Complex.normSq_apply, hre] at hnormSq
  exact Complex.ext (by simp [hre]) (by rw [Complex.one_im]; nlinarith)

private theorem pow_eq_one_of_convex_combo_pow {s : Finset ℕ} {w : ℕ → ℝ} {d : ℝ} {M : ℕ}
    {z : ℂ} (hz : ‖z‖ ≤ 1) (hw : ∀ k ∈ s, 0 ≤ w k) (hd : 0 ≤ d)
    (hsum_w : ∑ k ∈ s, w k + d = 1)
    (hid : (1 : ℂ) = ∑ k ∈ s, (w k : ℂ) * z ^ k + (d : ℂ) * z ^ M) :
    (∀ k ∈ s, 0 < w k → z ^ k = 1) ∧ (0 < d → z ^ M = 1) := by
  have hre := congrArg Complex.re hid
  simp only [Complex.one_re, Complex.add_re, Complex.re_sum, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  have heq : ∑ k ∈ s, w k * (1 - (z ^ k).re) = ∑ k ∈ s, w k - ∑ k ∈ s, w k * (z ^ k).re := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun k _ ↦ by ring
  have hzero : ∑ k ∈ s, w k * (1 - (z ^ k).re) + d * (1 - (z ^ M).re) = 0 := by
    calc ∑ k ∈ s, w k * (1 - (z ^ k).re) + d * (1 - (z ^ M).re)
          = (∑ k ∈ s, w k + d) - (∑ k ∈ s, w k * (z ^ k).re + d * (z ^ M).re) := by rw [heq]; ring
      _ = 1 - 1 := by rw [hsum_w]; exact congrArg (1 - ·) hre.symm
      _ = 0 := sub_self 1
  have hs_nn : 0 ≤ ∑ k ∈ s, w k * (1 - (z ^ k).re) := Finset.sum_nonneg fun k hk ↦
    mul_nonneg (hw k hk) (sub_nonneg.mpr (re_le_one_of_norm_le_one hz k))
  have hd_nn : 0 ≤ d * (1 - (z ^ M).re) :=
    mul_nonneg hd (sub_nonneg.mpr (re_le_one_of_norm_le_one hz M))
  refine ⟨fun k hk hwk ↦ ?_, fun hdp ↦ ?_⟩
  · have hterm := Finset.sum_eq_zero_iff_of_nonneg (fun j hj ↦
      mul_nonneg (hw j hj) (sub_nonneg.mpr (re_le_one_of_norm_le_one hz j))) |>.mp
      (by linarith : ∑ k ∈ s, w k * (1 - (z ^ k).re) = 0) k hk
    exact eq_one_of_norm_le_one_of_re_eq_one
      (by simpa [norm_pow] using pow_le_one₀ (norm_nonneg z) hz)
      (by have := (mul_eq_zero.mp hterm).resolve_left hwk.ne'; linarith)
  · have hd0 : d * (1 - (z ^ M).re) = 0 := by linarith
    exact eq_one_of_norm_le_one_of_re_eq_one
      (by simpa [norm_pow] using pow_le_one₀ (norm_nonneg z) hz)
      (by have := (mul_eq_zero.mp hd0).resolve_left hdp.ne'; linarith)

private theorem sum_inv_mul_sub_one {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 2 n, (1 : ℝ) / ((k : ℝ) * (k - 1)) + 1 / (n : ℝ) = 1 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le hn with h1 | hn1
    · have : n = 0 := by omega
      subst this; simp
    · rw [show Finset.Icc 2 (n + 1) = insert (n + 1) (Finset.Icc 2 n) by ext k; simp; omega,
        Finset.sum_insert (by simp)]
      have ih' := ih (by omega); push_cast
      have hdiff : 1 / (((n : ℝ) + 1) * ((n : ℝ) + 1 - 1)) + 1 / ((n : ℝ) + 1) = 1 / (n : ℝ) := by
        field_simp [Nat.cast_ne_zero.mpr (by omega : n ≠ 0), (by positivity : (n : ℝ) + 1 ≠ 0)]
        ring
      linear_combination ih' + hdiff

private theorem sum_Ico_inv_mul_succ {m : ℕ} (hm : 1 ≤ m) :
    ∑ j ∈ Finset.Ico 1 m, (1 : ℝ) / ((j : ℝ) * (j + 1)) + 1 / (m : ℝ) = 1 := by
  have hbij : ∑ j ∈ Finset.Ico 1 m, (1 : ℝ) / ((j : ℝ) * (j + 1)) =
      ∑ k ∈ Finset.Icc 2 m, (1 : ℝ) / ((k : ℝ) * (k - 1)) := Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ by rw [Finset.mem_Ico] at hj; rw [Finset.mem_Icc]; omega)
    (fun _ _ _ _ h ↦ by omega) (fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact
      ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩) (fun _ _ ↦ by push_cast; ring)
  rw [hbij]; exact sum_inv_mul_sub_one hm

private theorem one_sub_mul_aeval_truncLogPoly {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    (1 - z) * aeval z (truncLogPoly n) =
      1 - ∑ k ∈ Finset.Icc 2 n, (((1 : ℝ) / ((k : ℝ) * (k - 1)) : ℝ) : ℂ) * z ^ k -
        ((1 / (n : ℝ) : ℝ) : ℂ) * z ^ (n + 1) := by
  have haeval : aeval z (truncLogPoly n) = 1 + ∑ k ∈ Finset.Icc 1 n, z ^ k / (k : ℂ) := by
    simp only [truncLogPoly_def, map_add, map_one, map_sum, map_mul, map_pow, aeval_C, aeval_X,
      eq_ratCast, one_div]
    exact congrArg (1 + ·) (Finset.sum_congr rfl fun k _ ↦ by simp [div_eq_mul_inv, mul_comm])
  rw [haeval, one_sub_mul]
  have hsplit1 : ∑ k ∈ Finset.Icc 1 n, z ^ k / (k : ℂ) =
      z + ∑ k ∈ Finset.Icc 2 n, z ^ k / (k : ℂ) := by
    rw [show Finset.Icc 1 n = insert 1 (Finset.Icc 2 n) by ext k; simp; omega,
      Finset.sum_insert (by simp)]; simp
  have hsplit2 : z * (1 + ∑ k ∈ Finset.Icc 1 n, z ^ k / (k : ℂ)) =
      z + ∑ k ∈ Finset.Icc 2 n, z ^ k / ((k : ℂ) - 1) + z ^ (n + 1) / n := by
    rw [mul_add, mul_one, Finset.mul_sum, ← Finset.Ico_add_one_right_eq_Icc,
      Finset.sum_Ico_succ_top hn]
    have hlast : ∑ k ∈ Finset.Ico 1 n, z * (z ^ k / (k : ℂ)) + z * (z ^ n / (n : ℂ)) =
        ∑ k ∈ Finset.Ico 1 n, z ^ (k + 1) / (k : ℂ) + z ^ (n + 1) / n :=
      congrArg₂ (· + ·) (Finset.sum_congr rfl fun k _ ↦ by rw [pow_succ']; ring)
        (by rw [pow_succ']; ring)
    rw [hlast, ← add_assoc]; congr 2
    exact Finset.sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ by rw [Finset.mem_Ico] at hk; rw [Finset.mem_Icc]; omega)
      (fun _ _ _ _ h ↦ by omega) (fun j hj ↦ by rw [Finset.mem_Icc] at hj; exact
        ⟨j - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
      (fun k hk ↦ by rw [Finset.mem_Ico] at hk; push_cast; simp)
  conv_lhs => arg 1; arg 2; rw [hsplit1]
  conv_lhs => arg 2; rw [hsplit2]
  have hterm : ∑ k ∈ Finset.Icc 2 n, z ^ k / (k : ℂ) -
      ∑ k ∈ Finset.Icc 2 n, z ^ k / ((k : ℂ) - 1) =
      - ∑ k ∈ Finset.Icc 2 n, (((1 : ℝ) / ((k : ℝ) * (k - 1)) : ℝ) : ℂ) * z ^ k := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
    have hk1 : (k : ℂ) - 1 ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast (by have := (Finset.mem_Icc.mp hk).1; omega : k ≠ 1))
    push_cast; field_simp [hk0, hk1]; ring
  rw [show z ^ (n + 1) / (n : ℂ) = ((1 / (n : ℝ) : ℝ) : ℂ) * z ^ (n + 1) by push_cast; ring]
  linear_combination hterm

/-- By the Eneström–Kakeya argument, for `2 ≤ n` the polynomial `truncLogPoly n` has no roots in
the closed complex unit disc `{z : ℂ | ‖z‖ ≤ 1}`. -/
theorem truncLogPoly_aeval_ne_zero_of_norm_le_one {n : ℕ} (hn : 2 ≤ n) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    aeval z (truncLogPoly n) ≠ 0 := by
  intro hzero
  have hid := one_sub_mul_aeval_truncLogPoly (by omega : 1 ≤ n) z
  rw [hzero, mul_zero] at hid
  have ⟨hs, hd⟩ := pow_eq_one_of_convex_combo_pow (s := Finset.Icc 2 n) (M := n + 1) hz
    (fun k hk ↦ by
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
      have : 0 < (k : ℝ) * (k - 1) := by nlinarith
      positivity) (by positivity) (sum_inv_mul_sub_one (by omega)) (by linear_combination -hid)
  have hz2 : z ^ 2 = 1 := hs 2 (Finset.mem_Icc.mpr ⟨le_rfl, hn⟩) (by norm_num)
  have hz3 : z ^ 3 = 1 := by
    rcases eq_or_lt_of_le hn with rfl | hn3
    · exact hd (by norm_num)
    · exact hs 3 (Finset.mem_Icc.mpr ⟨by omega, hn3⟩) (by norm_num)
  rw [show z = 1 by calc z = z * z ^ 2 := by rw [hz2, mul_one]
    _ = z ^ 3 := by ring
    _ = 1 := hz3] at hzero
  have h1pos : (0 : ℝ) < (aeval (1 : ℂ) (truncLogPoly n)).re := by
    have h1re : (aeval (1 : ℂ) (truncLogPoly n)).re = 1 + ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k := by
      simp only [truncLogPoly_def, map_add, map_one, map_sum, map_mul, map_pow, aeval_X, one_pow,
        mul_one, Complex.add_re, Complex.one_re, Complex.re_sum, aeval_C, eq_ratCast, one_div]
      exact congrArg (1 + ·) (Finset.sum_congr rfl fun k _ ↦ by
        simp [← Complex.ofReal_natCast, ← Complex.ofReal_inv])
    have hsn : (0 : ℝ) ≤ ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / k :=
      Finset.sum_nonneg fun k _ ↦ by positivity
    rw [h1re]; linarith
  rw [hzero, Complex.zero_re] at h1pos; exact lt_irrefl 0 h1pos

private theorem truncLogPoly_eval_neg_one_ge {m : ℕ} (hm : 1 ≤ m) :
    (1 : ℚ) / ((2 * m : ℕ) : ℚ) ≤ (truncLogPoly (2 * m)).eval (-1 : ℚ) := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm with h1 | hm1
    · have : m = 0 := by omega
      subst this; norm_num [truncLogPoly_def, Finset.sum_Icc_succ_top]
    · have ih' := ih (by omega)
      have hstep : truncLogPoly (2 * (m + 1)) = truncLogPoly (2 * m) +
          C ((1 : ℚ) / ((2 * m + 1 : ℕ) : ℚ)) * Polynomial.X ^ (2 * m + 1) +
          C ((1 : ℚ) / ((2 * m + 2 : ℕ) : ℚ)) * Polynomial.X ^ (2 * m + 2) := by
        rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, truncLogPoly_succ, truncLogPoly_succ]
      rw [hstep, eval_add, eval_add, eval_mul, eval_C, eval_pow, eval_X, eval_mul, eval_C,
        eval_pow, eval_X,
        show (-1 : ℚ) ^ (2 * m + 1) = -1 by rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul],
        show (-1 : ℚ) ^ (2 * m + 2) = 1 by
          rw [show 2 * m + 2 = 2 * (m + 1) by omega, pow_mul, neg_one_sq, one_pow]]
      have hlt : (1 : ℚ) / ((2 * m + 1 : ℕ) : ℚ) < (1 : ℚ) / ((2 * m : ℕ) : ℚ) :=
        one_div_lt_one_div_of_lt (by exact_mod_cast (by omega : 0 < 2 * m))
          (by exact_mod_cast (by omega : 2 * m < 2 * m + 1))
      rw [show ((2 * (m + 1) : ℕ) : ℚ) = ((2 * m + 2 : ℕ) : ℚ) by
        exact_mod_cast (by omega : 2 * (m + 1) = 2 * m + 2)]
      linarith

/-- For even `n ≥ 2`, `(truncLogPoly n).eval (-1 : ℚ)` is strictly positive. -/
theorem truncLogPoly_eval_neg_one_pos {n : ℕ} (heven : Even n) (hn : 2 ≤ n) :
    0 < (truncLogPoly n).eval (-1 : ℚ) := by
  obtain ⟨m, rfl⟩ := even_iff_exists_two_mul.mp heven
  have hge := truncLogPoly_eval_neg_one_ge (by omega : 1 ≤ m)
  have hpos : (0 : ℚ) < 1 / ((2 * m : ℕ) : ℚ) :=
    one_div_pos.mpr (by exact_mod_cast (by omega : 0 < 2 * m))
  linarith

private theorem star_aeval_truncLogPoly (n : ℕ) (z : ℂ) :
    aeval (star z) (truncLogPoly n) = star (aeval z (truncLogPoly n)) := by
  simp only [truncLogPoly_def, map_add, map_one, map_sum, map_mul, map_pow, aeval_X, aeval_C,
    eq_ratCast, star_add, star_one, star_sum, star_mul, star_pow]
  congr 1; exact Finset.sum_congr rfl fun k _ ↦ by simp [mul_comm]

private theorem aeval_intTruncLogPoly_complex (n : ℕ) (z : ℂ) :
    aeval z (intTruncLogPoly n) = (Nat.lcmUpto n : ℂ) * aeval z (truncLogPoly n) := by
  have h := congrArg (aeval z) (map_intTruncLogPoly_rat n)
  have hl : (aeval z) ((intTruncLogPoly n).map (Int.castRingHom ℚ)) =
      aeval z (intTruncLogPoly n) := by simp only [aeval_def, Polynomial.eval₂_map]; congr 1
  simpa [hl] using h

private theorem prod_Ico_even_pair {m : ℕ} (hm : 1 ≤ m) (f : ℕ → ℂ) :
    ∏ k ∈ Finset.Ico 1 (2 * m), f k = f m * ∏ k ∈ Finset.Ico 1 m, (f k * f (2 * m - k)) := by
  have hdisj : Disjoint (Finset.Ico 1 m) ((Finset.Ico 1 m).image fun k ↦ 2 * m - k) :=
    Finset.disjoint_left.mpr fun x hx hy ↦ by
      rw [Finset.mem_Ico] at hx; rw [Finset.mem_image] at hy
      obtain ⟨k, hk, _⟩ := hy; rw [Finset.mem_Ico] at hk; omega
  have hm_not : m ∉ Finset.Ico 1 m ∪ (Finset.Ico 1 m).image (fun k ↦ 2 * m - k) := by
    simp only [Finset.mem_union, Finset.mem_Ico, Finset.mem_image, not_or]
    exact ⟨fun ⟨_, h⟩ ↦ h.false, fun ⟨k, ⟨_, _⟩, _⟩ ↦ by omega⟩
  have hunion : Finset.Ico 1 (2 * m) =
      insert m (Finset.Ico 1 m ∪ (Finset.Ico 1 m).image (fun k ↦ 2 * m - k)) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    refine ⟨fun ⟨hx1, hxm⟩ ↦ ?_,
      fun h ↦ by rcases h with rfl | ⟨hx1, hxm⟩ | ⟨k, ⟨hk1, hkm⟩, rfl⟩ <;> omega⟩
    rcases lt_trichotomy x m with h | rfl | h
    · exact Or.inr (Or.inl ⟨hx1, h⟩)
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨2 * m - x, ⟨by omega, by omega⟩, by omega⟩)
  rw [hunion, Finset.prod_insert hm_not, Finset.prod_union hdisj, Finset.prod_image
    (fun a ha b hb _ ↦ by rw [Finset.mem_coe, Finset.mem_Ico] at ha hb; omega),
    Finset.prod_mul_distrib]

private theorem prod_Ico_odd_pair {m : ℕ} (f : ℕ → ℂ) :
    ∏ k ∈ Finset.Ico 1 (2 * m + 1), f k = ∏ k ∈ Finset.Icc 1 m, (f k * f (2 * m + 1 - k)) := by
  have hdisj : Disjoint (Finset.Icc 1 m) ((Finset.Icc 1 m).image fun k ↦ 2 * m + 1 - k) :=
    Finset.disjoint_left.mpr fun x hx hy ↦ by
      rw [Finset.mem_Icc] at hx; rw [Finset.mem_image] at hy
      obtain ⟨k, hk, _⟩ := hy; rw [Finset.mem_Icc] at hk; omega
  have hunion : Finset.Ico 1 (2 * m + 1) =
      Finset.Icc 1 m ∪ (Finset.Icc 1 m).image (fun k ↦ 2 * m + 1 - k) := by
    ext x; simp only [Finset.mem_Ico, Finset.mem_union, Finset.mem_Icc, Finset.mem_image]
    refine ⟨fun ⟨hx1, hxm⟩ ↦ ?_,
      fun h ↦ by rcases h with ⟨hx1, hxm⟩ | ⟨k, ⟨hk1, hkm⟩, rfl⟩ <;> omega⟩
    rcases le_or_gt x m with h | h
    · exact Or.inl ⟨hx1, h⟩
    · exact Or.inr ⟨2 * m + 1 - x, ⟨by omega, by omega⟩, by omega⟩
  rw [hunion, Finset.prod_union hdisj, Finset.prod_image (fun a ha b hb _ ↦ by
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb; omega), Finset.prod_mul_distrib]

/-- For every `1 ≤ n`, the integral resultant `P n` is strictly positive. -/
theorem P_pos {n : ℕ} (hn : 1 ≤ n) : 0 < P n := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simp
  let ω := Complex.exp (2 * Real.pi * Complex.I / n)
  have hω : IsPrimitiveRoot ω n := Complex.isPrimitiveRoot_exp n (by omega)
  let f : ℕ → ℂ := fun k ↦ aeval (ω ^ k) (truncLogPoly n)
  have hpair : ∀ k ∈ Finset.Ico 1 n, f k * f (n - k) = ((Complex.normSq (f k) : ℝ) : ℂ) := by
    intro k hk; rw [Finset.mem_Ico] at hk
    have hnorm : ‖ω ^ k‖ = 1 := by rw [norm_pow, hω.norm'_eq_one (by omega), one_pow]
    have hinv : ω ^ (n - k) = (ω ^ k)⁻¹ := eq_inv_of_mul_eq_one_left <| by
      rw [← pow_add, Nat.sub_add_cancel hk.2.le, hω.pow_eq_one]
    have hstar : star (ω ^ k) = (ω ^ k)⁻¹ := eq_inv_of_mul_eq_one_right <| by
      change (ω ^ k) * starRingEnd ℂ (ω ^ k) = 1
      rw [Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow]
    rw [show f (n - k) = star (f k) by simp only [f, hinv, ← hstar, star_aeval_truncLogPoly]]
    change f k * starRingEnd ℂ (f k) = _; rw [Complex.mul_conj]
  have hpair_pos : ∀ k ∈ Finset.Ico 1 n, 0 < Complex.normSq (f k) := fun k _ ↦
    Complex.normSq_pos.mpr (truncLogPoly_aeval_ne_zero_of_norm_le_one hn2
      (by rw [norm_pow, hω.norm'_eq_one (by omega), one_pow]))
  have hprod_pos : ∃ r : ℝ, 0 < r ∧ ∏ k ∈ Finset.Ico 1 n, f k = (r : ℂ) := by
    rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
    · have hm2 : n = 2 * m := by omega
      have hm_neg : ω ^ m = -1 := (sq_eq_one_iff.mp (by
        rw [← pow_mul, mul_comm m 2, ← hm2, hω.pow_eq_one])).resolve_left (by
        rw [hω.pow_eq_one_iff_dvd]; exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      have hfm : f m = ((((truncLogPoly n).eval (-1 : ℚ) : ℚ) : ℝ) : ℂ) := by
        have h1 : (-1 : ℂ) = algebraMap ℚ ℂ (-1 : ℚ) := by simp
        simp only [f, hm_neg, h1, aeval_algebraMap_apply]; norm_cast
      have hsub : ∀ k ∈ Finset.Ico 1 m, k ∈ Finset.Ico 1 n := fun k hk ↦ by
        rw [Finset.mem_Ico] at hk ⊢; omega
      refine ⟨(((truncLogPoly n).eval (-1 : ℚ) : ℚ) : ℝ) *
          ∏ k ∈ Finset.Ico 1 m, Complex.normSq (f k),
        mul_pos (by exact_mod_cast truncLogPoly_eval_neg_one_pos ⟨m, hm⟩ hn2)
          (Finset.prod_pos fun k hk ↦ hpair_pos k (hsub k hk)), ?_⟩
      rw [hm2, prod_Ico_even_pair (by omega) f, ← hm2, hfm, Complex.ofReal_mul, Complex.ofReal_prod]
      congr 1; exact Finset.prod_congr rfl fun k hk ↦ hpair k (hsub k hk)
    · have hsub : ∀ k ∈ Finset.Icc 1 m, k ∈ Finset.Ico 1 n := fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; rw [Finset.mem_Ico]; omega
      refine ⟨∏ k ∈ Finset.Icc 1 m, Complex.normSq (f k),
        Finset.prod_pos fun k hk ↦ hpair_pos k (hsub k hk), ?_⟩
      rw [hm, prod_Ico_odd_pair f, ← hm, Complex.ofReal_prod]
      exact Finset.prod_congr rfl fun k hk ↦ hpair k (hsub k hk)
  obtain ⟨r, hrpos, hr⟩ := hprod_pos
  have hP : (P n : ℂ) = (((Nat.lcmUpto n : ℝ) ^ (n - 1) * r : ℝ) : ℂ) := by
    rw [P_coe_complex_eq_prod hn hω]
    have hmap : ∀ k : ℕ, aeval (ω ^ k) (intTruncLogPoly n) = (Nat.lcmUpto n : ℂ) * f k :=
      fun k ↦ aeval_intTruncLogPoly_complex n (ω ^ k)
    simp_rw [hmap, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Ico, hr]; push_cast; rfl
  have hPr : (P n : ℝ) = (Nat.lcmUpto n : ℝ) ^ (n - 1) * r := by exact_mod_cast hP
  exact_mod_cast (hPr ▸ mul_pos (pow_pos (Nat.cast_pos.mpr (Nat.lcmUpto_pos n)) _) hrpos)

/-- For `1 ≤ n`, `P n` is nonzero. -/
theorem P_ne_zero {n : ℕ} (hn : 1 ≤ n) : P n ≠ 0 := (P_pos hn).ne'

/-- For `1 ≤ n`, `(truncLogPoly n).discr` is nonzero. -/
theorem truncLogPoly_discr_ne_zero {n : ℕ} (hn : 1 ≤ n) : (truncLogPoly n).discr ≠ 0 := by
  rw [discr_truncLogPoly hn]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (div_ne_zero (Nat.cast_ne_zero.mpr (by omega))
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero n)))))
    (Int.cast_ne_zero.mpr (P_ne_zero hn))

/-! ### Valuation and non-squareness helpers -/

/-- For a prime `p`, `padicValNat p (Nat.lcmUpto n) = Nat.log p n`. -/
theorem padicValNat_lcmUpto {p n : ℕ} (hp : p.Prime) :
    padicValNat p (Nat.lcmUpto n) = Nat.log p n := by
  rw [Nat.padicValNat_def, ← Nat.factorization_def _ hp, Nat.factorization_lcmUpto n hp]

/-- For a prime `p` and `1 ≤ n`, the `p`-adic valuation of `(truncLogPoly n).discr` splits as
`v_p(n) - (n - 1) * v_p(L_n) + v_p(P_n)`. -/
theorem padicValRat_discr_truncLogPoly {p n : ℕ} (hp : p.Prime) (hn : 1 ≤ n) :
    padicValRat p (truncLogPoly n).discr =
      (padicValNat p n : ℤ) - ((n - 1 : ℕ) : ℤ) * (padicValNat p (Nat.lcmUpto n) : ℤ) +
        (padicValInt p (P n) : ℤ) := by
  have : Fact p.Prime := ⟨hp⟩
  rw [discr_truncLogPoly hn, mul_assoc, show ∀ k : ℕ, ∀ q : ℚ,
      padicValRat p ((-1 : ℚ) ^ k * q) = padicValRat p q from fun k q ↦ by
    rcases Nat.even_or_odd k with he | ho
    · rw [he.neg_one_pow, one_mul]
    · rw [ho.neg_one_pow, neg_one_mul, padicValRat.neg]]
  have hn0 : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL0 : (Nat.lcmUpto n : ℚ) ^ (n - 1) ≠ 0 :=
    pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.lcmUpto_ne_zero n))
  rw [padicValRat.mul (div_ne_zero hn0 hL0) (Int.cast_ne_zero.mpr (P_ne_zero hn)),
    padicValRat.div hn0 hL0, padicValRat.pow, padicValRat.of_nat, padicValRat.of_nat,
    padicValRat.of_int, ← Nat.padicValNat_def, ← Nat.padicValNat_def]

/-- A rational number with odd `p`-adic valuation at a prime `p` is not a rational square. -/
theorem not_isSquare_rat_of_odd_padicValRat {p : ℕ} (hp : p.Prime) {q : ℚ}
    (hodd : Odd (padicValRat p q)) : ¬ IsSquare q := fun hsq ↦
  Int.not_even_iff_odd.mpr hodd ((Rat.isSquare_iff_even_factorization.mp hsq).2 p hp)

/-- If `p` is prime, `p ∤ b`, and `a * b⁻¹` is not a square in `ZMod p`, then `(a : ℚ) / b` is
not a rational square. -/
theorem not_isSquare_rat_of_not_isSquare_zmod {p : ℕ} (hp : p.Prime) {a b : ℤ}
    (hb : ¬ (p : ℤ) ∣ b) (hns : ¬ IsSquare ((a : ZMod p) * (b : ZMod p)⁻¹)) :
    ¬ IsSquare ((a : ℚ) / b) := by
  have : Fact p.Prime := ⟨hp⟩
  rintro ⟨r, hr⟩
  have hb0 : b ≠ 0 := by rintro rfl; exact hb (dvd_zero _)
  have hrq : (a : ℚ) / b = (r.num : ℚ) ^ 2 / (r.den : ℚ) ^ 2 := by
    rw [hr, ← sq]; nth_rw 1 [← Rat.num_div_den r]; rw [div_pow]
  have hZ : a * (r.den : ℤ) ^ 2 = b * r.num ^ 2 := by
    have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have hb0q : (b : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hb0
    exact_mod_cast (by field_simp [hb0q, hden0] at hrq; linarith :
      (a : ℚ) * (r.den : ℚ) ^ 2 = (b : ℚ) * (r.num : ℚ) ^ 2)
  have hrden_ndvd : ¬ p ∣ r.den := fun hpd ↦ by
    have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have h1 : (p : ℤ) ∣ b * r.num ^ 2 :=
      hZ ▸ dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr hpd) two_ne_zero) _
    exact hp.not_dvd_one (r.reduced ▸ Nat.dvd_gcd
      (Int.natCast_dvd.mp (hpZ.dvd_of_dvd_pow ((hpZ.dvd_or_dvd h1).resolve_left hb))) hpd)
  have hmod := congrArg (Int.castRingHom (ZMod p)) hZ
  simp only [map_mul, map_pow, Int.coe_castRingHom, Int.cast_natCast] at hmod
  have hbz : (b : ZMod p) ≠ 0 := by simpa [ZMod.intCast_zmod_eq_zero_iff_dvd] using hb
  have hdenz : (r.den : ZMod p) ≠ 0 := by simpa [ZMod.natCast_eq_zero_iff] using hrden_ndvd
  apply hns; refine ⟨(r.num : ZMod p) * (r.den : ZMod p)⁻¹, ?_⟩
  rw [← sq, mul_pow]; field_simp [hbz, hdenz]; exact hmod

/-! ### Section 4 invariants: `X` and `exceptionalPrimes` -/

/-- Product representation of `(X m : ℂ)` over `1 ≤ k < m` for any primitive `m`-th root of
unity `ω : ℂ`. -/
theorem X_coe_complex_eq_prod {m : ℕ} (hm : 1 ≤ m) {ω : ℂ} (hω : IsPrimitiveRoot ω m) :
    (X m : ℂ) = ∏ k ∈ Finset.Ico 1 m,
        ((1 : ℂ) / m + ∑ j ∈ Finset.Ico 1 m, (1 / (j : ℂ)) * ω ^ (j * k)) := by
  let g : ℚ[X] :=
    C ((1 : ℚ) / m) + ∑ j ∈ Finset.Ico 1 m, C ((1 : ℚ) / j) * Polynomial.X ^ j
  rw [show (X m : ℂ) = ((truncLogDerivPoly m).map (Int.castRingHom ℂ)).resultant
        (g.map (algebraMap ℚ ℂ)) from by
      change algebraMap ℚ ℂ (X m) = _
      rw [X_def, ← resultant_map_of_natDegree_eq (algebraMap ℚ ℂ)
        (natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℚ ℂ)) _)
        (natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℚ ℂ)) _), Polynomial.map_map]
      rfl,
    resultant_eq_prod_eval _ _ _ le_rfl (IsAlgClosed.splits _),
    ((monic_truncLogDerivPoly hm).map (Int.castRingHom ℂ)).leadingCoeff, one_pow, one_mul,
    show ((truncLogDerivPoly m).map (Int.castRingHom ℂ)).roots =
      (Finset.Ico 1 m).val.map (fun k ↦ ω ^ k) by
        simpa [aroots_def] using aroots_truncLogDerivPoly_complex hm hω,
    Multiset.map_map, Finset.prod_eq_multiset_prod]
  congr 1; refine Multiset.map_congr rfl fun k _ ↦ ?_
  simp only [Function.comp_apply, g, eval_map_algebraMap, map_add, aeval_C, map_sum,
    map_mul, map_pow, aeval_X]
  exact congrArg₂ (· + ·) (by simp)
    (Finset.sum_congr rfl fun j _ ↦ by rw [← pow_mul, mul_comm k j]; simp)

private theorem mul_geomRecip {m : ℕ} (hm : 1 ≤ m) (z : ℂ) :
    z * ∑ j ∈ Finset.range m, z ^ j / ((j : ℂ) + 1) =
      ∑ j ∈ Finset.Ico 1 m, z ^ j / (j : ℂ) + z ^ m / m := by
  rw [Finset.mul_sum]; have hm1 : m = (m - 1) + 1 := by omega
  conv_lhs => rw [hm1, Finset.sum_range_succ]
  refine congrArg₂ (· + ·) (Finset.sum_bij (fun j _ ↦ j + 1)
    (fun j hj ↦ by rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega)
    (fun _ _ _ _ h ↦ by omega) (fun j hj ↦ by rw [Finset.mem_Ico] at hj; exact
      ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩)
    (fun j _ ↦ by push_cast; rw [pow_succ']; ring)) ?_
  have h1 : (m - 1 : ℕ) + 1 = m := hm1.symm
  rw [show ((m - 1 : ℕ) : ℂ) + 1 = (m : ℂ) by exact_mod_cast h1,
    show z ^ m = z ^ ((m - 1) + 1) by rw [h1], pow_succ']; ring

private theorem geomRecip_ne_zero {m : ℕ} (hm : 2 ≤ m) {z : ℂ} (hz : ‖z‖ ≤ 1) (hz1 : z ≠ 1) :
    ∑ j ∈ Finset.range m, z ^ j / ((j : ℂ) + 1) ≠ 0 := by
  intro hH0; let H : ℂ := ∑ j ∈ Finset.range m, z ^ j / ((j : ℂ) + 1)
  have h1zH : (1 - z) * H = 1 -
      ∑ j ∈ Finset.Ico 1 m, (((1 : ℝ) / ((j : ℝ) * (j + 1)) : ℝ) : ℂ) * z ^ j -
      ((1 / (m : ℝ) : ℝ) : ℂ) * z ^ m := by
    rw [one_sub_mul]
    conv_lhs => arg 1; rw [show H = 1 + ∑ j ∈ Finset.Ico 1 m, z ^ j / ((j : ℂ) + 1) by
      dsimp only [H]; rw [show Finset.range m = insert 0 (Finset.Ico 1 m) by ext j; simp; omega,
        Finset.sum_insert (by simp)]; simp]
    conv_lhs => arg 2; rw [show z * H = ∑ j ∈ Finset.Ico 1 m, z ^ j / (j : ℂ) + z ^ m / m from
      mul_geomRecip (by omega) z]
    have hdiff : ∑ j ∈ Finset.Ico 1 m, z ^ j / ((j : ℂ) + 1) -
        ∑ j ∈ Finset.Ico 1 m, z ^ j / (j : ℂ) =
        - ∑ j ∈ Finset.Ico 1 m, (((1 : ℝ) / ((j : ℝ) * (j + 1)) : ℝ) : ℂ) * z ^ j := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj0 : (j : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Ico.mp hj).1; omega)
      have hj1 : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast (by positivity : (j : ℝ) + 1 ≠ 0)
      push_cast; field_simp [hj0, hj1]; ring
    rw [show z ^ m / (m : ℂ) = ((1 / (m : ℝ) : ℝ) : ℂ) * z ^ m by push_cast; ring]
    linear_combination hdiff
  have hH0' : H = 0 := hH0; rw [hH0', mul_zero] at h1zH
  have ⟨hs, _⟩ := pow_eq_one_of_convex_combo_pow (s := Finset.Ico 1 m) (M := m) hz (fun j hj ↦ by
      have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (Finset.mem_Ico.mp hj).1
      positivity) (by positivity) (sum_Ico_inv_mul_succ (by omega)) (by linear_combination -h1zH)
  exact hz1 (by simpa using hs 1 (Finset.mem_Ico.mpr ⟨le_rfl, hm⟩) (by norm_num))

/-- By the Eneström–Kakeya argument on `∑_{j=0}^{m-1} x^j / (j + 1)`, `X m ≠ 0` for `1 ≤ m`. -/
theorem X_ne_zero {m : ℕ} (hm : 1 ≤ m) : X m ≠ 0 := by
  let ω := Complex.exp (2 * Real.pi * Complex.I / m)
  have hω : IsPrimitiveRoot ω m := Complex.isPrimitiveRoot_exp m (by omega)
  intro hX0; have hC0 : (X m : ℂ) = 0 := by rw [hX0, Rat.cast_zero]
  rw [X_coe_complex_eq_prod hm hω, Finset.prod_eq_zero_iff] at hC0
  obtain ⟨k, hk, hfk⟩ := hC0; rw [Finset.mem_Ico] at hk
  let z : ℂ := ω ^ k
  have hz_pow : z ^ m = 1 := by rw [← pow_mul, mul_comm k m, pow_mul, hω.pow_eq_one, one_pow]
  have hzH : z * ∑ j ∈ Finset.range m, z ^ j / ((j : ℂ) + 1) =
      (1 : ℂ) / m + ∑ j ∈ Finset.Ico 1 m, (1 / (j : ℂ)) * ω ^ (j * k) := by
    rw [mul_geomRecip hm z, hz_pow, add_comm]
    refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [← pow_mul, mul_comm k j]; simp [div_eq_mul_inv, mul_comm]
  rw [← hzH] at hfk
  exact geomRecip_ne_zero (by omega) (by rw [norm_pow, hω.norm'_eq_one (by omega), one_pow])
    (by rw [ne_eq, hω.pow_eq_one_iff_dvd]; exact Nat.not_dvd_of_pos_of_lt hk.1 hk.2)
    ((mul_eq_zero.mp hfk).resolve_left fun hz0 ↦ by simp [hz0, show m ≠ 0 by omega] at hz_pow)

private theorem mem_num_primeFactors_iff_pos_padicValRat {ℓ : ℕ} {q : ℚ} (hq : q ≠ 0) :
    ℓ ∈ q.num.natAbs.primeFactors ↔ ℓ.Prime ∧ 0 < padicValRat ℓ q := by
  have hnum0 : q.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  simp only [Nat.mem_primeFactors, ne_eq, hnum0, not_false_eq_true, and_true]
  refine and_congr_right fun hℓ ↦ ?_
  rw [show ℓ ∣ q.num.natAbs ↔ 0 < multiplicity ℓ q.num.natAbs from
    ⟨fun hdvd ↦ by have : Fact ℓ.Prime := ⟨hℓ⟩; exact one_le_multiplicity_of_dvd hnum0 hdvd,
     dvd_of_one_le_multiplicity⟩, padicValRat_def, padicValInt]
  rcases Rat.num_or_den_zero_padicVal q hℓ with h1 | h2
  · rw [padicValInt] at h1; omega
  · rw [h2]; omega

/-- For `1 ≤ m`, a natural number `ℓ` belongs to `exceptionalPrimes m` if and only if `ℓ` is
prime, `0 < padicValRat ℓ (X m)` or `0 < padicValRat ℓ (Y m)`, and `(m * ℓ) % 4 = 1`. -/
theorem mem_exceptionalPrimes_iff {m ℓ : ℕ} (hm : 1 ≤ m) :
    ℓ ∈ exceptionalPrimes m ↔
      ℓ.Prime ∧ (0 < padicValRat ℓ (X m) ∨ 0 < padicValRat ℓ (Y m)) ∧ (m * ℓ) % 4 = 1 := by
  rw [exceptionalPrimes_def, Finset.mem_filter, Finset.mem_union,
    mem_num_primeFactors_iff_pos_padicValRat (X_ne_zero hm),
    mem_num_primeFactors_iff_pos_padicValRat (Y_pos hm).ne']
  tauto

end Papers.arxiv_2401_14138
