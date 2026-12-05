module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunle Adegoke, Robert Frontczak, Taras Goy,
   "Combinatorial sums, series and integrals involving odd harmonic numbers", arXiv:2401.02470,
   https://arxiv.org/abs/2401.02470v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kunle Adegoke, Robert Frontczak, and Taras Goy, "Combinatorial sums, series and integrals involving
odd harmonic numbers", arXiv:2401.02470 (arXiv:2401.02470v1), https://arxiv.org/abs/2401.02470v1.
Original paper copyright © 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2401_02470/README.md.
-/

public import Papers.arxiv_2401_02470.LogIntegral

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Shifted-Denominator Central-Binomial Odd-Harmonic Series and Corollary 23

This module formalizes the second block of Section 5 (`L710–776`) of Adegoke, Frontczak, and Goy
(*Combinatorial sums, series and integrals involving odd harmonic numbers*, `arXiv:2401.02470v1`),
proved entirely under standard Lean axioms:
* Chen's Corollary 9 (`\eqref{chen_cor}`, `L711–713`) and `Theorem 22` (`L715–755`) for
  $\sum_{n=0}^\infty \binom{2n}{n} \frac{O_n}{n+m+1} x^n$ ($m \in \mathbb{N}$, $|x| < 1/4$);
* `Corollary 23` (`L757–776`): $m = 1$ generating series (`L760`), specializations at $x = \pm 1/8$
  (`L765–766`), disproofs of the printed alternating forms (`L770`, `L773`) with `n ↦ t` at $t = 0$,
  and repaired non-alternating $L_{n+t}$ and $F_{n+t}$ identities for all $t \in \mathbb{Z}$.

## Main declarations (in `Papers.arxiv_2401_02470`)

* `hasSum_centralBinom_mul_oddHarmonic_div_add_add_one`,
  `hasSum_centralBinom_mul_oddHarmonic_div_add_add_one_zero`
* `hasSum_catalan_mul_oddHarmonic`, `hasSum_catalan_mul_oddHarmonic_zero`
* `hasSum_centralBinom_mul_oddHarmonic_div_add_two`,
  `hasSum_centralBinom_mul_oddHarmonic_div_add_two_zero`,
  `hasSum_centralBinom_mul_oddHarmonic_div_add_two_mul_eight_pow`,
  `hasSum_neg_one_pow_mul_centralBinom_mul_oddHarmonic_div_add_two_mul_eight_pow`
* `hasSum_centralBinom_mul_oddHarmonic_mul_lucas_div_add_two_mul_eight_pow`,
  `hasSum_centralBinom_mul_oddHarmonic_mul_fib_div_add_two_mul_eight_pow`,
  `not_cor23_printed_lucas_zero`, `not_cor23_printed_fib_zero`

## Source correspondence & errata

* Section 5 (`L710–776`) of `arXiv:2401.02470v1`.
* **Corollary 23 special cases (`L770–776`)**: the printed identities include spurious $(-1)^n$
  factors on the left-hand sides and the free summation index $n$ in $F_{n-2}, L_{n-2}$ on the
  right-hand sides; replacing $n - 2$ with $t - 2$ and dropping $(-1)^n$ yields valid identities
  for all $t \in \mathbb{Z}$, while the printed alternating forms fail at $t = 0$.
-/

public section

namespace Papers.arxiv_2401_02470

open Filter Finset Real
open scoped BigOperators Topology goldenRatio

/-! ### Private Golden-Ratio and Harmonic Helpers -/

private lemma sqrt5_pos : (0 : ℝ) < √5 := by positivity

private lemma sqrt5_sq : √5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

private lemma abs_goldenRatio_div_two_lt_one : |φ / 2| < 1 := by
  have h5 : √5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hphi2 : φ < 2 := by simp only [Real.goldenRatio]; linarith
  rw [abs_of_pos (div_pos Real.goldenRatio_pos zero_lt_two)]
  linarith

private lemma abs_goldenConj_div_two_lt_one : |ψ / 2| < 1 := by
  have h5 : 2 < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h5' : √5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hpsi1 : -1 < ψ := by simp only [Real.goldenConj]; linarith
  rw [abs_of_neg (div_neg_of_neg_of_pos Real.goldenConj_neg zero_lt_two)]
  linarith

private lemma oddHarmonic_le_natCast (n : ℕ) : Harmonic.oddHarmonic n 1 ≤ (n : ℝ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [oddHarmonic_one_succ]
    have hle : 1 / (2 * (n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
    push_cast; linarith

private lemma succ_mul_catalan_eq_centralBinom (n : ℕ) :
    ((n : ℝ) + 1) * (catalan n : ℝ) = (Nat.centralBinom n : ℝ) := by
  have hnat : (n + 1) * catalan n = Nat.centralBinom n := by
    rw [catalan_eq_centralBinom_div]
    exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom n)
  have hR : ((n + 1 : ℕ) : ℝ) * (catalan n : ℝ) = (Nat.centralBinom n : ℝ) := by exact_mod_cast hnat
  push_cast at hR; exact hR

/-! ### Theorem 22 (`L715–755`) and Chen Corollary 9 (`\eqref{chen_cor}`, `L711–713`) -/

private lemma hasDerivAt_thm22_Q {y : ℝ} (hy : 0 < 1 - 4 * y) :
    HasDerivAt (fun z : ℝ ↦ √(1 - 4 * z) / 2 * (Real.log √(1 - 4 * z) - 1))
      (-Real.log (1 - 4 * y) / (2 * √(1 - 4 * y))) y := by
  have hrt_pos : 0 < √(1 - 4 * y) := Real.sqrt_pos.mpr hy
  have hlin : HasDerivAt (fun z : ℝ ↦ 1 - 4 * z) (-4) y := by
    simpa using ((hasDerivAt_id y).const_mul 4).const_sub 1
  have hrt : HasDerivAt (fun z : ℝ ↦ √(1 - 4 * z)) (-2 / √(1 - 4 * y)) y := by
    refine ((Real.hasDerivAt_sqrt hy.ne').comp y hlin).congr_deriv ?_; ring
  have hlog : HasDerivAt (fun z : ℝ ↦ Real.log √(1 - 4 * z) - 1)
      ((-2 / √(1 - 4 * y)) / √(1 - 4 * y)) y := by
    simpa using (hrt.log hrt_pos.ne').sub_const 1
  refine ((hrt.div_const 2).mul hlog).congr_deriv ?_
  rw [Real.log_sqrt hy.le]
  field_simp [hrt_pos.ne']; ring

private lemma hasDerivAt_thm22_Aj (j : ℕ) {y : ℝ} (hy : 0 < 1 - 4 * y) :
    HasDerivAt (fun z : ℝ ↦
        (1 - 4 * z) ^ (j + 1) * √(1 - 4 * z) / (2 * (j : ℝ) + 3) *
            (Real.log √(1 - 4 * z) - (2 * (j : ℝ) + 4) / (2 * (j : ℝ) + 3)) +
          (2 * (j : ℝ) + 4) / (2 * (j : ℝ) + 3) ^ 2)
      (-2 * (1 - 4 * y) ^ j * √(1 - 4 * y) * (Real.log √(1 - 4 * y) - 1)) y := by
  have hrt_pos : 0 < √(1 - 4 * y) := Real.sqrt_pos.mpr hy
  have hsq : √(1 - 4 * y) ^ 2 = 1 - 4 * y := Real.sq_sqrt hy.le
  have hlin : HasDerivAt (fun z : ℝ ↦ 1 - 4 * z) (-4) y := by
    simpa using ((hasDerivAt_id y).const_mul 4).const_sub 1
  have hpow : HasDerivAt (fun z : ℝ ↦ (1 - 4 * z) ^ (j + 1))
      (((j : ℝ) + 1) * (1 - 4 * y) ^ j * (-4)) y := by
    refine (hlin.pow (j + 1)).congr_deriv ?_; simp only [Nat.add_sub_cancel]; push_cast; ring
  have hrt : HasDerivAt (fun z : ℝ ↦ √(1 - 4 * z)) (-2 / √(1 - 4 * y)) y := by
    refine ((Real.hasDerivAt_sqrt hy.ne').comp y hlin).congr_deriv ?_; ring
  have h2j3 : 2 * (j : ℝ) + 3 ≠ 0 := by positivity
  have hmul : HasDerivAt (fun z : ℝ ↦ (1 - 4 * z) ^ (j + 1) * √(1 - 4 * z) / (2 * (j : ℝ) + 3))
      (-2 * (1 - 4 * y) ^ j * √(1 - 4 * y)) y := by
    refine ((hpow.mul hrt).div_const (2 * (j : ℝ) + 3)).congr_deriv ?_
    rw [pow_succ]; field_simp [hrt_pos.ne', h2j3]; simp only [hsq]; ring
  have hlog : HasDerivAt (fun z : ℝ ↦ Real.log √(1 - 4 * z) - (2 * (j : ℝ) + 4) / (2 * (j : ℝ) + 3))
      ((-2 / √(1 - 4 * y)) / √(1 - 4 * y)) y := by
    simpa using (hrt.log hrt_pos.ne').sub_const ((2 * (j : ℝ) + 4) / (2 * (j : ℝ) + 3))
  refine ((hmul.mul hlog).add_const _).congr_deriv ?_
  rw [pow_succ]; field_simp [hrt_pos.ne', h2j3]; simp only [hsq]; ring

/-- **Theorem 22** (`Section 5`, `L715–755`, $|x| < 1/4$, $x \ne 0$):
$\sum_{n=0}^\infty \binom{2n}{n} \frac{O_n}{n + m + 1} x^n$ for all $m \in \mathbb{N}$ and
$|x| < 1/4$ ($x \ne 0$). -/
theorem hasSum_centralBinom_mul_oddHarmonic_div_add_add_one (m : ℕ) {x : ℝ}
    (hx : |x| < 1 / 4) (hx0 : x ≠ 0) :
    HasSum (fun n : ℕ ↦
        (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + (m : ℝ) + 1) * x ^ n)
      (√(1 - 4 * x) / (2 * x) * (Real.log √(1 - 4 * x) - 1) +
        (0 : ℝ) ^ m / (2 * x ^ (m + 1)) +
        (m : ℝ) / (4 ^ m * x ^ (m + 1)) * ∑ j ∈ range m, (-1 : ℝ) ^ j * ((m - 1).choose j : ℝ) *
          ((1 - 4 * x) ^ ((j : ℝ) + 3 / 2) / (2 * (j : ℝ) + 3) *
              (Real.log √(1 - 4 * x) - (2 * (j : ℝ) + 4) / (2 * (j : ℝ) + 3)) +
            (2 * (j : ℝ) + 4) / (2 * (j : ℝ) + 3) ^ 2)) := by
  let f : ℕ → ℝ → ℝ := fun n y ↦
    (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + (m : ℝ) + 1) * y ^ (n + m + 1)
  let g : ℕ → ℝ → ℝ := fun n y ↦
    (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 * y ^ (n + m)
  have hsum_f : ∀ y ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4), Summable (fun n ↦ f n y) := by
    intro y hy
    have hy_abs : |y| < 1 / 4 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
    have h4y : |4 * abs y| < 1 := by
      rw [abs_of_nonneg (by positivity)]; linarith
    have hmaj : Summable (fun n : ℕ ↦ ((n + 1).choose 1 : ℝ) * (4 * |y|) ^ n) :=
      (hasSum_choose_add_mul_pow 1 h4y).summable
    refine hmaj.of_norm_bounded fun n ↦ ?_
    dsimp [f]
    rw [abs_mul, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (Harmonic.oddHarmonic_nonneg n 1), abs_of_pos (by positivity), abs_pow]
    have hcb : (Nat.centralBinom n : ℝ) ≤ 4 ^ n := by exact_mod_cast Nat.centralBinom_le_four_pow n
    have hO : Harmonic.oddHarmonic n 1 ≤ (n : ℝ) := oddHarmonic_le_natCast n
    have hy1 : |y| ≤ 1 := by linarith
    have hpow_le : |y| ^ (n + m + 1) ≤ |y| ^ n := by
      rw [add_assoc, pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg y) hy1)
    have hden : 1 ≤ (n : ℝ) + (m : ℝ) + 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) n, Nat.cast_nonneg (α := ℝ) m]
    have hO_div : Harmonic.oddHarmonic n 1 / ((n : ℝ) + (m : ℝ) + 1) ≤
        ((n + 1).choose 1 : ℝ) := by
      calc Harmonic.oddHarmonic n 1 / ((n : ℝ) + (m : ℝ) + 1)
          ≤ Harmonic.oddHarmonic n 1 / 1 := by gcongr; exact Harmonic.oddHarmonic_nonneg n 1
        _ ≤ (n : ℝ) := by linarith
        _ ≤ ((n + 1).choose 1 : ℝ) := by simp
    have hO_nn : 0 ≤ Harmonic.oddHarmonic n 1 / ((n : ℝ) + (m : ℝ) + 1) :=
      div_nonneg (Harmonic.oddHarmonic_nonneg n 1) (by positivity)
    calc (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + (m : ℝ) + 1) *
          |y| ^ (n + m + 1)
        = (Nat.centralBinom n : ℝ) * (Harmonic.oddHarmonic n 1 / ((n : ℝ) + (m : ℝ) + 1)) *
          |y| ^ (n + m + 1) := by ring
      _ ≤ 4 ^ n * ((n + 1).choose 1 : ℝ) * |y| ^ n := by gcongr
      _ = ((n + 1).choose 1 : ℝ) * (4 * |y|) ^ n := by rw [mul_pow]; ring
  let S : ℝ → ℝ := fun y ↦ ∑' n : ℕ, f n y
  have hderiv_S : ∀ y ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4),
      HasDerivAt S (y ^ m * (-Real.log (1 - 4 * y) / (2 * √(1 - 4 * y)))) y := by
    intro y hy
    have hy_abs : |y| < 1 / 4 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
    set r : ℝ := (|y| + 1 / 4) / 2
    have hr0 : 0 ≤ r := by positivity
    have hr14 : r < 1 / 4 := by simp only [r]; linarith
    have hy_mem : y ∈ Set.Ioo (-r) r := abs_lt.mp (by simp only [r]; linarith)
    let u : ℕ → ℝ := fun n ↦ ((n + 1).choose 1 : ℝ) * (4 * r) ^ n
    have hu : Summable u :=
      (hasSum_choose_add_mul_pow 1 (by rw [abs_of_nonneg (by positivity)]; linarith)).summable
    have hd_all : ∀ n z, z ∈ Set.Ioo (-r) r → HasDerivAt (f n) (g n z) z := fun n z _ ↦ by
      dsimp [f, g]
      have hd := ((hasDerivAt_id z).pow (n + m + 1)).const_mul
        ((Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + (m : ℝ) + 1))
      refine hd.congr_deriv ?_
      simp only [Nat.add_sub_cancel, id_eq, mul_one]
      have hden : (n : ℝ) + (m : ℝ) + 1 ≠ 0 := by positivity
      push_cast; field_simp [hden]
    have hbd_all : ∀ n z, z ∈ Set.Ioo (-r) r → ‖g n z‖ ≤ u n := fun n z hz ↦ by
      dsimp [g, u]
      have hzr : |z| ≤ r := (abs_lt.mpr hz).le
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (Harmonic.oddHarmonic_nonneg n 1), abs_pow]
      have hcb : (Nat.centralBinom n : ℝ) ≤ 4 ^ n := by
        exact_mod_cast Nat.centralBinom_le_four_pow n
      have hO : Harmonic.oddHarmonic n 1 ≤ ((n + 1).choose 1 : ℝ) := by
        calc Harmonic.oddHarmonic n 1 ≤ (n : ℝ) := oddHarmonic_le_natCast n
          _ ≤ ((n + 1).choose 1 : ℝ) := by simp
      have hr1 : r ≤ 1 := by linarith
      have hzr_pow : |z| ^ (n + m) ≤ r ^ n := by
        rw [pow_add]
        exact (mul_le_of_le_one_right (by positivity)
            (pow_le_one₀ (abs_nonneg z) (hzr.trans hr1))).trans
          (pow_le_pow_left₀ (abs_nonneg z) hzr n)
      calc (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 * |z| ^ (n + m)
          ≤ 4 ^ n * ((n + 1).choose 1 : ℝ) * r ^ n := by
            gcongr; exact Harmonic.oddHarmonic_nonneg n 1
        _ = ((n + 1).choose 1 : ℝ) * (4 * r) ^ n := by rw [mul_pow]; ring
    have hderiv := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
      hd_all hbd_all hy_mem (hsum_f y hy) hy_mem
    have hsum_g := (hasSum_centralBinom_mul_oddHarmonic_mul_pow hy_abs).mul_left (y ^ m)
    have hts : ∑' n : ℕ, g n y = y ^ m * (-Real.log (1 - 4 * y) / (2 * √(1 - 4 * y))) := by
      rw [← hsum_g.tsum_eq]
      refine tsum_congr fun n ↦ ?_
      dsimp [g]; rw [pow_add]; ring
    rwa [hts] at hderiv
  let R : ℝ → ℝ := fun y ↦
    y ^ m * (√(1 - 4 * y) / 2 * (Real.log √(1 - 4 * y) - 1)) + (0 : ℝ) ^ m / 2 +
      (m : ℝ) / 4 ^ m * ∑ j ∈ range m, (-1 : ℝ) ^ j * ((m - 1).choose j : ℝ) *
        ((1 - 4 * y) ^ (j + 1) * √(1 - 4 * y) / (2 * (j : ℝ) + 3) *
            (Real.log √(1 - 4 * y) - (2 * (j : ℝ) + 4) / (2 * (j : ℝ) + 3)) +
          (2 * (j : ℝ) + 4) / (2 * (j : ℝ) + 3) ^ 2)
  have hR_deriv : ∀ y ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4),
      HasDerivAt R (y ^ m * (-Real.log (1 - 4 * y) / (2 * √(1 - 4 * y)))) y := by
    intro y hy
    have h14 : 0 < 1 - 4 * y := by linarith [hy.2]
    have hQ := hasDerivAt_thm22_Q h14
    have hym := hasDerivAt_pow m y
    have hsum_d :
        HasDerivAt (fun z : ℝ ↦ ∑ j ∈ range m, (-1 : ℝ) ^ j * ((m - 1).choose j : ℝ) *
            ((1 - 4 * z) ^ (j + 1) * √(1 - 4 * z) / (2 * (j : ℝ) + 3) *
                (Real.log √(1 - 4 * z) - (2 * (j : ℝ) + 4) / (2 * (j : ℝ) + 3)) +
              (2 * (j : ℝ) + 4) / (2 * (j : ℝ) + 3) ^ 2))
          (∑ j ∈ range m, (-1 : ℝ) ^ j * ((m - 1).choose j : ℝ) *
            (-2 * (1 - 4 * y) ^ j * √(1 - 4 * y) * (Real.log √(1 - 4 * y) - 1))) y := by
      refine HasDerivAt.fun_sum fun j _ ↦ (hasDerivAt_thm22_Aj j h14).const_mul _
    have htot := ((hym.mul hQ).add_const ((0 : ℝ) ^ m / 2)).add (hsum_d.const_mul ((m : ℝ) / 4 ^ m))
    refine htot.congr_deriv ?_
    rcases m with _ | k
    · simp
    · have hbin :
          ∑ j ∈ range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) *
              (-2 * (1 - 4 * y) ^ j * √(1 - 4 * y) * (Real.log √(1 - 4 * y) - 1)) =
            (-2 * √(1 - 4 * y) * (Real.log √(1 - 4 * y) - 1)) * (4 * y) ^ k := by
        have hadd := add_pow (-(1 - 4 * y)) 1 k
        rw [show -(1 - 4 * y) + 1 = 4 * y by ring] at hadd
        calc _ = (-2 * √(1 - 4 * y) * (Real.log √(1 - 4 * y) - 1)) *
                ∑ j ∈ range (k + 1), (-(1 - 4 * y)) ^ j * 1 ^ (k - j) * (k.choose j : ℝ) := by
              rw [mul_sum]
              refine sum_congr rfl fun j _ ↦ ?_
              rw [one_pow, mul_one, neg_eq_neg_one_mul (1 - 4 * y), mul_pow]; ring
          _ = _ := by rw [← hadd]
      simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
      rw [hbin, mul_pow]
      have h4k : (4 : ℝ) ^ (k + 1) ≠ 0 := by positivity
      field_simp [h4k]; ring
  have hx_mem : x ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4) :=
    ⟨by linarith [(abs_lt.mp hx).1], (abs_lt.mp hx).2⟩
  have hconst : S x - R x = S 0 - R 0 :=
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun y hy ↦ ((hderiv_S y hy).sub (hR_deriv y hy)).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ ((hderiv_S y hy).sub (hR_deriv y hy)).deriv.trans (sub_self _))
      hx_mem ⟨by norm_num, by norm_num⟩
  have hS0 : S 0 = 0 := by dsimp [S, f]; simp [tsum_zero]
  have hR0 : R 0 = 0 := by
    dsimp [R]
    rcases m with _ | k
    · norm_num
    · simp only [Nat.succ_ne_zero, ne_eq, not_false_eq_true, zero_pow, zero_mul, mul_zero,
        sub_zero, zero_div, add_zero, zero_add, Nat.add_sub_cancel]
      have hzero : ∑ j ∈ range (k + 1), (-1 : ℝ) ^ j * (k.choose j : ℝ) *
          ((1 : ℝ) ^ (j + 1) * √1 / (2 * (j : ℝ) + 3) *
              (Real.log √1 - (2 * (j : ℝ) + 4) / (2 * (j : ℝ) + 3)) +
            (2 * (j : ℝ) + 4) / (2 * (j : ℝ) + 3) ^ 2) = 0 := by
        refine sum_eq_zero fun j _ ↦ ?_
        have h2j3 : 2 * (j : ℝ) + 3 ≠ 0 := by positivity
        simp only [one_pow, Real.sqrt_one, Real.log_one, zero_sub, mul_one]
        field_simp [h2j3]; ring
      rw [hzero, mul_zero]
  have hSx_eq : S x = R x := by linarith [hconst, hS0, hR0]
  have hS_has : HasSum (fun n : ℕ ↦ f n x) (S x) := (hsum_f x hx_mem).hasSum
  rw [hSx_eq] at hS_has
  have hdiv := hS_has.div_const (x ^ (m + 1))
  have h14x : 0 < 1 - 4 * x := by linarith [abs_lt.mp hx]
  have hrpow : ∀ j : ℕ, (1 - 4 * x) ^ ((j : ℝ) + 3 / 2) = (1 - 4 * x) ^ (j + 1) * √(1 - 4 * x) := by
    intro j
    rw [show (j : ℝ) + 3 / 2 = ((j + 1 : ℕ) : ℝ) + 1 / 2 by push_cast; ring,
      Real.rpow_add h14x, Real.rpow_natCast, ← Real.sqrt_eq_rpow]
  have hR_div : R x / x ^ (m + 1) =
      √(1 - 4 * x) / (2 * x) * (Real.log √(1 - 4 * x) - 1) + (0 : ℝ) ^ m / (2 * x ^ (m + 1)) +
        (m : ℝ) / (4 ^ m * x ^ (m + 1)) * ∑ j ∈ range m, (-1 : ℝ) ^ j * ((m - 1).choose j : ℝ) *
          ((1 - 4 * x) ^ ((j : ℝ) + 3 / 2) / (2 * (j : ℝ) + 3) *
              (Real.log √(1 - 4 * x) - (2 * (j : ℝ) + 4) / (2 * (j : ℝ) + 3)) +
            (2 * (j : ℝ) + 4) / (2 * (j : ℝ) + 3) ^ 2) := by
    simp only [hrpow]
    dsimp [R]
    have hxm : x ^ (m + 1) ≠ 0 := pow_ne_zero _ hx0
    have h4m : (4 : ℝ) ^ m ≠ 0 := by positivity
    rw [pow_succ]; field_simp [hx0, hxm, h4m]
  rw [hR_div] at hdiv
  refine hdiv.congr_fun fun n ↦ ?_
  dsimp [f]
  have hxm : x ^ (m + 1) ≠ 0 := pow_ne_zero _ hx0
  rw [add_assoc n m 1, pow_add]
  field_simp [hxm]

/-- **Theorem 22** (`Section 5`, `L716–722`, $x = 0$):
$\sum_{n=0}^\infty \binom{2n}{n} \frac{O_n}{n + m + 1} 0^n = 0$. -/
theorem hasSum_centralBinom_mul_oddHarmonic_div_add_add_one_zero (m : ℕ) :
    HasSum (fun n : ℕ ↦
        (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + (m : ℝ) + 1) *
          (0 : ℝ) ^ n) 0 := by
  refine hasSum_zero.congr_fun fun n ↦ ?_
  rcases n with _ | k <;> simp

/-- **Chen Corollary 9** (`Section 5`, `\eqref{chen_cor}`, `L711–713`, $|x| < 1/4$, $x \ne 0$):
$\sum_{n=0}^\infty C_n O_n x^n =
\frac{1}{2x} \big(1 - \sqrt{1 - 4x} + \sqrt{1 - 4x} \ln\sqrt{1 - 4x}\big)$. -/
theorem hasSum_catalan_mul_oddHarmonic {x : ℝ} (hx : |x| < 1 / 4) (hx0 : x ≠ 0) :
    HasSum (fun n : ℕ ↦ (catalan n : ℝ) * Harmonic.oddHarmonic n 1 * x ^ n)
      (1 / (2 * x) * (1 - √(1 - 4 * x) + √(1 - 4 * x) * Real.log √(1 - 4 * x))) := by
  have h := hasSum_centralBinom_mul_oddHarmonic_div_add_add_one 0 hx hx0
  simp only [pow_zero, one_div, zero_add, pow_one, Nat.cast_zero, add_zero, zero_div, range_zero,
    sum_empty, mul_zero] at h
  have hrhs : √(1 - 4 * x) / (2 * x) * (Real.log √(1 - 4 * x) - 1) + (2 * x)⁻¹ =
      1 / (2 * x) * (1 - √(1 - 4 * x) + √(1 - 4 * x) * Real.log √(1 - 4 * x)) := by
    rw [one_div]; ring
  rw [hrhs] at h
  refine h.congr_fun fun n ↦ ?_
  rw [← succ_mul_catalan_eq_centralBinom n]
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn1]

/-- **Chen Corollary 9** (`Section 5`, `\eqref{chen_cor}`, $x = 0$):
$\sum_{n=0}^\infty C_n O_n 0^n = 0$. -/
theorem hasSum_catalan_mul_oddHarmonic_zero :
    HasSum (fun n : ℕ ↦ (catalan n : ℝ) * Harmonic.oddHarmonic n 1 * (0 : ℝ) ^ n) 0 := by
  refine hasSum_zero.congr_fun fun n ↦ ?_
  rcases n with _ | k <;> simp

/-! ### Corollary 23 (`L757–776`), Specializations, Errata Disproofs, and Repaired Forms -/

/-- **Corollary 23** (`Section 5`, `L757–762`, $|x| < 1/4$, $x \ne 0$):
$\sum_{n=0}^\infty \binom{2n}{n} \frac{O_n}{n + 2} x^n =
\frac{\sqrt{1 - 4x}}{2x}(\ln\sqrt{1 - 4x} - 1) +
\frac{(1 - 4x)^{3/2}}{36 x^2}(3\ln\sqrt{1 - 4x} - 4) + \frac{1}{9 x^2}$. -/
theorem hasSum_centralBinom_mul_oddHarmonic_div_add_two {x : ℝ} (hx : |x| < 1 / 4) (hx0 : x ≠ 0) :
    HasSum (fun n : ℕ ↦
        (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) * x ^ n)
      (√(1 - 4 * x) / (2 * x) * (Real.log √(1 - 4 * x) - 1) +
        (1 - 4 * x) ^ (3 / 2 : ℝ) / (36 * x ^ 2) * (3 * Real.log √(1 - 4 * x) - 4) +
        1 / (9 * x ^ 2)) := by
  have h := hasSum_centralBinom_mul_oddHarmonic_div_add_add_one 1 hx hx0
  simp only [Nat.cast_one, pow_one, zero_div, zero_add, range_one, sum_singleton, pow_zero,
    Nat.sub_self, Nat.choose_self, mul_one, Nat.cast_zero, mul_zero,
    show (0 : ℝ) + 3 / 2 = 3 / 2 by norm_num] at h
  norm_num at h
  have hrhs :
      √(1 - 4 * x) / (2 * x) * (Real.log √(1 - 4 * x) - 1) +
          (x ^ 2)⁻¹ * (1 / 4) *
            ((1 - 4 * x) ^ (3 / 2 : ℝ) / 3 * (Real.log √(1 - 4 * x) - 4 / 3) + 4 / 9) =
        √(1 - 4 * x) / (2 * x) * (Real.log √(1 - 4 * x) - 1) +
          (1 - 4 * x) ^ (3 / 2 : ℝ) / (36 * x ^ 2) * (3 * Real.log √(1 - 4 * x) - 4) +
          1 / (9 * x ^ 2) := by
    field_simp [hx0]; ring
  rw [hrhs] at h
  refine h.congr_fun fun n ↦ ?_
  rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]

/-- **Corollary 23** (`Section 5`, `L757–762`, $x = 0$):
$\sum_{n=0}^\infty \binom{2n}{n} \frac{O_n}{n + 2} 0^n = 0$. -/
theorem hasSum_centralBinom_mul_oddHarmonic_div_add_two_zero :
    HasSum (fun n : ℕ ↦
        (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) * (0 : ℝ) ^ n) 0 := by
  refine hasSum_zero.congr_fun fun n ↦ ?_
  rcases n with _ | k <;> simp

/-- **Corollary 23 Specialization 1** (`Section 5`, `L765`, $x = 1/8$):
$\sum_{n=0}^\infty \binom{2n}{n} \frac{O_n}{(n + 2) 8^n} =
\frac{1}{9}(64 - 34\sqrt{2} - 15\sqrt{2}\ln 2)$. -/
theorem hasSum_centralBinom_mul_oddHarmonic_div_add_two_mul_eight_pow :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 /
        (((n : ℝ) + 2) * 8 ^ n))
      (1 / 9 * (64 - 34 * √2 - 15 * √2 * Real.log 2)) := by
  have h := hasSum_centralBinom_mul_oddHarmonic_div_add_two (x := 1 / 8) (by norm_num) (by norm_num)
  have h14 : (1 : ℝ) - 4 * (1 / 8 : ℝ) = 1 / 2 := by norm_num
  have hrt : √(1 / 2 : ℝ) = √2 / 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [show (√2 : ℝ) ≠ 0 by positivity]; linarith [h2]
  have hrpow : (1 / 2 : ℝ) ^ (3 / 2 : ℝ) = √2 / 4 := by
    rw [show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add (by norm_num),
      Real.rpow_one, ← Real.sqrt_eq_rpow, hrt]; ring
  have hlog : Real.log (√2 / 2) = -Real.log 2 / 2 := by
    rw [Real.log_div (by positivity) (by norm_num), Real.log_sqrt (by norm_num)]; ring
  rw [h14, hrt, hrpow, hlog] at h
  have hrhs :
      √2 / 2 / (2 * (1 / 8 : ℝ)) * (-Real.log 2 / 2 - 1) +
          √2 / 4 / (36 * (1 / 8 : ℝ) ^ 2) * (3 * (-Real.log 2 / 2) - 4) +
          1 / (9 * (1 / 8 : ℝ) ^ 2) =
        1 / 9 * (64 - 34 * √2 - 15 * √2 * Real.log 2) := by ring
  rw [hrhs] at h
  refine h.congr_fun fun n ↦ ?_
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  have h8 : (1 / 8 : ℝ) ^ n * 8 ^ n = 1 := by rw [← mul_pow]; norm_num
  field_simp [hn2]
  calc (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 =
        (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 * ((1 / 8 : ℝ) ^ n * 8 ^ n) := by
          rw [h8, mul_one]
    _ = _ := by ring

/-- **Corollary 23 Specialization 2** (`Section 5`, `L766`, $x = -1/8$):
$\sum_{n=0}^\infty (-1)^n \binom{2n}{n} \frac{O_n}{(n + 2) 8^n} =
\frac{1}{9}(64 - 30\sqrt{6} + 9\sqrt{6}\ln(3/2))$. -/
theorem hasSum_neg_one_pow_mul_centralBinom_mul_oddHarmonic_div_add_two_mul_eight_pow :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 /
        (((n : ℝ) + 2) * 8 ^ n))
      (1 / 9 * (64 - 30 * √6 + 9 * √6 * Real.log (3 / 2))) := by
  have h := hasSum_centralBinom_mul_oddHarmonic_div_add_two (x := -1 / 8)
    (by norm_num) (by norm_num)
  have h14 : (1 : ℝ) - 4 * (-1 / 8 : ℝ) = 3 / 2 := by norm_num
  have hrt : √(3 / 2 : ℝ) = √6 / 2 := by
    have h6 : √6 = √3 * √2 := by rw [← Real.sqrt_mul (by norm_num)]; norm_num
    rw [Real.sqrt_div (by norm_num), h6]
    have h2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [show (√2 : ℝ) ≠ 0 by positivity]; linarith [h2]
  have hrpow : (3 / 2 : ℝ) ^ (3 / 2 : ℝ) = 3 * √6 / 4 := by
    calc (3 / 2 : ℝ) ^ (3 / 2 : ℝ) = (3 / 2 : ℝ) ^ ((1 : ℝ) + 1 / 2) := by norm_num
      _ = (3 / 2 : ℝ) * √(3 / 2) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, ← Real.sqrt_eq_rpow]
      _ = _ := by rw [hrt]; ring
  have hlog : Real.log (√6 / 2) = Real.log (3 / 2) / 2 := by
    rw [← hrt, Real.log_sqrt (by norm_num)]
  rw [h14, hrt, hrpow, hlog] at h
  have hrhs :
      √6 / 2 / (2 * (-1 / 8 : ℝ)) * (Real.log (3 / 2) / 2 - 1) +
          3 * √6 / 4 / (36 * (-1 / 8 : ℝ) ^ 2) * (3 * (Real.log (3 / 2) / 2) - 4) +
          1 / (9 * (-1 / 8 : ℝ) ^ 2) =
        1 / 9 * (64 - 30 * √6 + 9 * √6 * Real.log (3 / 2)) := by ring
  rw [hrhs] at h
  refine h.congr_fun fun n ↦ ?_
  have hn2 : (n : ℝ) + 2 ≠ 0 := by positivity
  rw [neg_div, one_div, neg_eq_neg_one_mul (8⁻¹ : ℝ), mul_pow, inv_pow]
  field_simp [hn2]

private noncomputable def cor23RHS (x : ℝ) : ℝ :=
  √(1 - 4 * x) / (2 * x) * (Real.log √(1 - 4 * x) - 1) +
    (1 - 4 * x) ^ (3 / 2 : ℝ) / (36 * x ^ 2) * (3 * Real.log √(1 - 4 * x) - 4) + 1 / (9 * x ^ 2)

private lemma cor23_phi_div_eight :
    cor23RHS (φ / 8) =
      64 / 9 * ψ ^ 2 +
        √2 * ψ ^ 2 * (-Real.log 2 / 2 - Real.log φ - 1) * 2 +
        4 * √2 / 9 * ψ ^ 5 * (3 / 2 * Real.log 2 + 3 * Real.log φ + 4) := by
  have h14 : 1 - 4 * (φ / 8) = 1 / (2 * φ ^ 2) := by
    have h1 : 1 - 4 * (φ / 8) = ψ ^ 2 / 2 := by
      linarith [Real.goldenConj_sq, Real.goldenRatio_add_goldenConj]
    have h2 : φ ^ 2 * ψ ^ 2 = 1 := by
      rw [← mul_pow, Real.goldenRatio_mul_goldenConj]; norm_num
    rw [h1, div_eq_div_iff (by norm_num) (by positivity)]
    calc ψ ^ 2 * (2 * φ ^ 2) = 2 * (φ ^ 2 * ψ ^ 2) := by ring
      _ = 1 * 2 := by rw [h2]; ring
  have h14_pos : 0 < 1 - 4 * (φ / 8) := by rw [h14]; positivity
  have hrt : √(1 - 4 * (φ / 8)) = -ψ / √2 := by
    have hpsi : -ψ > 0 := neg_pos.mpr Real.goldenConj_neg
    have h14' : 1 - 4 * (φ / 8) = (-ψ / √2) ^ 2 := by
      rw [div_pow, neg_sq, show √2 ^ 2 = 2 by exact Real.sq_sqrt (by norm_num)]
      linarith [Real.goldenConj_sq, Real.goldenRatio_add_goldenConj]
    rw [h14', Real.sqrt_sq (by positivity)]
  have hrpow : (1 - 4 * (φ / 8)) ^ (3 / 2 : ℝ) = -ψ ^ 3 / (2 * √2) := by
    rw [show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add h14_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow, hrt]
    have h1 : 1 - 4 * (φ / 8) = ψ ^ 2 / 2 := by
      linarith [Real.goldenConj_sq, Real.goldenRatio_add_goldenConj]
    rw [h1]; ring
  have hlog : Real.log √(1 - 4 * (φ / 8)) = -Real.log 2 / 2 - Real.log φ := by
    rw [hrt, ← Real.inv_goldenRatio,
      Real.log_div (inv_ne_zero Real.goldenRatio_ne_zero) (by positivity),
      Real.log_inv, Real.log_sqrt (by norm_num)]
    ring
  have hinv_phi : φ⁻¹ = -ψ := Real.inv_goldenRatio
  have hphi0 : φ ≠ 0 := Real.goldenRatio_ne_zero
  have hrt2 : √2 ≠ 0 := by positivity
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  dsimp [cor23RHS]
  rw [hlog, hrt, hrpow]
  calc
    -ψ / √2 / (2 * (φ / 8)) * (-Real.log 2 / 2 - Real.log φ - 1) +
        -ψ ^ 3 / (2 * √2) / (36 * (φ / 8) ^ 2) * (3 * (-Real.log 2 / 2 - Real.log φ) - 4) +
        1 / (9 * (φ / 8) ^ 2)
      = 4 * φ⁻¹ * (-ψ / √2) * (-Real.log 2 / 2 - Real.log φ - 1) +
          16 / 9 * (φ⁻¹) ^ 2 * (-ψ ^ 3 / (2 * √2)) * (-3 / 2 * Real.log 2 - 3 * Real.log φ - 4) +
          64 / 9 * (φ⁻¹) ^ 2 := by field_simp [hphi0]; ring
    _ = 4 * (-ψ) * (-ψ / √2) * (-Real.log 2 / 2 - Real.log φ - 1) +
          16 / 9 * (-ψ) ^ 2 * (-ψ ^ 3 / (2 * √2)) * (-3 / 2 * Real.log 2 - 3 * Real.log φ - 4) +
          64 / 9 * (-ψ) ^ 2 := by rw [hinv_phi]
    _ = _ := by field_simp [hrt2]; ring_nf; rw [hsq2]; ring

private lemma cor23_psi_div_eight :
    cor23RHS (ψ / 8) =
      64 / 9 * φ ^ 2 -
        2 * √2 * φ ^ 2 * (-Real.log 2 / 2 + Real.log φ - 1) +
        4 * √2 / 9 * φ ^ 5 * (-3 / 2 * Real.log 2 + 3 * Real.log φ - 4) := by
  have h14 : 1 - 4 * (ψ / 8) = φ ^ 2 / 2 := by
    linarith [Real.goldenRatio_sq, Real.goldenRatio_add_goldenConj]
  have h14_pos : 0 < 1 - 4 * (ψ / 8) := by rw [h14]; positivity
  have hrt : √(1 - 4 * (ψ / 8)) = φ / √2 := by
    have h14' : 1 - 4 * (ψ / 8) = (φ / √2) ^ 2 := by
      rw [div_pow, show √2 ^ 2 = 2 by exact Real.sq_sqrt (by norm_num), h14]
    rw [h14', Real.sqrt_sq (div_nonneg Real.goldenRatio_pos.le (by positivity))]
  have hrpow : (1 - 4 * (ψ / 8)) ^ (3 / 2 : ℝ) = φ ^ 3 / (2 * √2) := by
    rw [show (3 / 2 : ℝ) = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add h14_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow, hrt, h14]; ring
  have hlog : Real.log √(1 - 4 * (ψ / 8)) = -Real.log 2 / 2 + Real.log φ := by
    rw [hrt, Real.log_div Real.goldenRatio_ne_zero (by positivity), Real.log_sqrt (by norm_num)]
    ring
  have hinv_psi : ψ⁻¹ = -φ := Real.inv_goldenConj
  have hpsi0 : ψ ≠ 0 := Real.goldenConj_ne_zero
  have hrt2 : √2 ≠ 0 := by positivity
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  dsimp [cor23RHS]
  rw [hlog, hrt, hrpow]
  calc
    φ / √2 / (2 * (ψ / 8)) * (-Real.log 2 / 2 + Real.log φ - 1) +
        φ ^ 3 / (2 * √2) / (36 * (ψ / 8) ^ 2) * (3 * (-Real.log 2 / 2 + Real.log φ) - 4) +
        1 / (9 * (ψ / 8) ^ 2)
      = 4 * ψ⁻¹ * (φ / √2) * (-Real.log 2 / 2 + Real.log φ - 1) +
          16 / 9 * (ψ⁻¹) ^ 2 * (φ ^ 3 / (2 * √2)) * (-3 / 2 * Real.log 2 + 3 * Real.log φ - 4) +
          64 / 9 * (ψ⁻¹) ^ 2 := by field_simp [hpsi0]; ring
    _ = 4 * (-φ) * (φ / √2) * (-Real.log 2 / 2 + Real.log φ - 1) +
          16 / 9 * (-φ) ^ 2 * (φ ^ 3 / (2 * √2)) * (-3 / 2 * Real.log 2 + 3 * Real.log φ - 4) +
          64 / 9 * (-φ) ^ 2 := by rw [hinv_psi]
    _ = _ := by field_simp [hrt2]; ring_nf; rw [hsq2]; ring

private lemma phi_zpow_mul_psi_pow (t : ℤ) (k : ℕ) :
    φ ^ t * ψ ^ k = (-1 : ℝ) ^ k * φ ^ (t - (k : ℤ)) := by
  have h1 : φ ^ t = φ ^ (t - (k : ℤ)) * φ ^ (k : ℤ) := by
    rw [← zpow_add₀ Real.goldenRatio_ne_zero]; congr 1; ring
  rw [h1, mul_assoc, zpow_natCast, ← mul_pow, Real.goldenRatio_mul_goldenConj, mul_comm]

private lemma psi_zpow_mul_phi_pow (t : ℤ) (k : ℕ) :
    ψ ^ t * φ ^ k = (-1 : ℝ) ^ k * ψ ^ (t - (k : ℤ)) := by
  have h1 : ψ ^ t = ψ ^ (t - (k : ℤ)) * ψ ^ (k : ℤ) := by
    rw [← zpow_add₀ Real.goldenConj_ne_zero]; congr 1; ring
  rw [h1, mul_assoc, zpow_natCast, ← mul_pow, mul_comm ψ φ, Real.goldenRatio_mul_goldenConj,
    mul_comm]

private lemma sqrt10_eq : √10 = √2 * √5 := by
  rw [← Real.sqrt_mul (by norm_num)]; norm_num

/-- **Repaired Corollary 23 Lucas Case** (`Section 5`, `L770–772`, all $t \in \mathbb{Z}$):
drops the spurious $(-1)^n$ on the left-hand side and replaces free $n - 2$ with $t - 2$ on the
right-hand side. -/
theorem hasSum_centralBinom_mul_oddHarmonic_mul_lucas_div_add_two_mul_eight_pow (t : ℤ) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 *
        (Int.lucas ((n : ℤ) + t) : ℝ) / (((n : ℝ) + 2) * 8 ^ n))
      (64 / 9 * (Int.lucas (t - 2) : ℝ) -
        √10 * ((Int.fib (t - 2) : ℝ) + 2 / 3 * (Int.fib (t - 5) : ℝ)) * Real.log 2 -
        2 * √2 * ((Int.lucas (t - 2) : ℝ) + 2 / 3 * (Int.lucas (t - 5) : ℝ)) * Real.log φ -
        2 * √10 * ((Int.fib (t - 2) : ℝ) + 8 / 9 * (Int.fib (t - 5) : ℝ))) := by
  have h1 : |φ / 8| < 1 / 4 := by
    have := abs_goldenRatio_div_two_lt_one
    rw [show φ / 8 = (φ / 2) / 4 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have h2 : |ψ / 8| < 1 / 4 := by
    have := abs_goldenConj_div_two_lt_one
    rw [show ψ / 8 = (ψ / 2) / 4 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hs1 := (hasSum_centralBinom_mul_oddHarmonic_div_add_two h1
    (div_ne_zero Real.goldenRatio_ne_zero (by norm_num))).mul_left (φ ^ t)
  have hs2 := (hasSum_centralBinom_mul_oddHarmonic_div_add_two h2
    (div_ne_zero Real.goldenConj_ne_zero (by norm_num))).mul_left (ψ ^ t)
  have hadd := hs1.add hs2
  change HasSum _ (φ ^ t * cor23RHS (φ / 8) + ψ ^ t * cor23RHS (ψ / 8)) at hadd
  have hrhs :
      φ ^ t * cor23RHS (φ / 8) + ψ ^ t * cor23RHS (ψ / 8) =
        64 / 9 * (Int.lucas (t - 2) : ℝ) -
          √10 * ((Int.fib (t - 2) : ℝ) + 2 / 3 * (Int.fib (t - 5) : ℝ)) * Real.log 2 -
          2 * √2 * ((Int.lucas (t - 2) : ℝ) + 2 / 3 * (Int.lucas (t - 5) : ℝ)) * Real.log φ -
          2 * √10 * ((Int.fib (t - 2) : ℝ) + 8 / 9 * (Int.fib (t - 5) : ℝ)) := by
    rw [cor23_phi_div_eight, cor23_psi_div_eight, coe_lucas_eq (t - 2), coe_lucas_eq (t - 5),
      Real.coe_intFib_eq, Real.coe_intFib_eq, sqrt10_eq]
    have hL2 := phi_zpow_mul_psi_pow t 2
    have hL5 := phi_zpow_mul_psi_pow t 5
    have hR2 := psi_zpow_mul_phi_pow t 2
    have hR5 := psi_zpow_mul_phi_pow t 5
    simp only [even_two, Even.neg_one_pow, one_mul,
      show (-1 : ℝ) ^ 5 = -1 by norm_num, neg_one_mul] at hL2 hL5 hR2 hR5
    calc _ = 64 / 9 * (φ ^ t * ψ ^ 2 + ψ ^ t * φ ^ 2) -
            √2 * (φ ^ t * ψ ^ 2 - ψ ^ t * φ ^ 2) * Real.log 2 -
            2 / 3 * √2 * (-(φ ^ t * ψ ^ 5) + ψ ^ t * φ ^ 5) * Real.log 2 -
            2 * √2 * (φ ^ t * ψ ^ 2 + ψ ^ t * φ ^ 2) * Real.log φ -
            4 / 3 * √2 * (-(φ ^ t * ψ ^ 5) - ψ ^ t * φ ^ 5) * Real.log φ -
            2 * √2 * (φ ^ t * ψ ^ 2 - ψ ^ t * φ ^ 2) -
            16 / 9 * √2 * (-(φ ^ t * ψ ^ 5) + ψ ^ t * φ ^ 5) := by ring
      _ = _ := by
          rw [hL2, hL5, hR2, hR5]
          field_simp [sqrt5_pos.ne']; ring
  rw [hrhs] at hadd
  refine hadd.congr_fun fun n ↦ ?_
  have hphi_pow : (φ / 8) ^ n = φ ^ n / 8 ^ n := div_pow φ 8 n
  have hpsi_pow : (ψ / 8) ^ n = ψ ^ n / 8 ^ n := div_pow ψ 8 n
  rw [coe_lucas_eq, zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero,
    zpow_natCast, zpow_natCast, hphi_pow, hpsi_pow]
  simp only [div_eq_mul_inv, mul_inv]; ring

/-- **Repaired Corollary 23 Fibonacci Case** (`Section 5`, `L773–776` repaired for all
$t \in \mathbb{Z}$): drops the spurious $(-1)^n$ on the left-hand side and replaces free $n - 2$
with $t - 2$ on the right-hand side. -/
theorem hasSum_centralBinom_mul_oddHarmonic_mul_fib_div_add_two_mul_eight_pow (t : ℤ) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 *
        (Int.fib ((n : ℤ) + t) : ℝ) / (((n : ℝ) + 2) * 8 ^ n))
      (64 / 9 * (Int.fib (t - 2) : ℝ) -
        √10 / 5 * ((Int.lucas (t - 2) : ℝ) + 2 / 3 * (Int.lucas (t - 5) : ℝ)) * Real.log 2 -
        2 * √2 * ((Int.fib (t - 2) : ℝ) + 2 / 3 * (Int.fib (t - 5) : ℝ)) * Real.log φ -
        2 * √10 / 5 * ((Int.lucas (t - 2) : ℝ) + 8 / 9 * (Int.lucas (t - 5) : ℝ))) := by
  have h1 : |φ / 8| < 1 / 4 := by
    have := abs_goldenRatio_div_two_lt_one
    rw [show φ / 8 = (φ / 2) / 4 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have h2 : |ψ / 8| < 1 / 4 := by
    have := abs_goldenConj_div_two_lt_one
    rw [show ψ / 8 = (ψ / 2) / 4 by ring, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith
  have hs1 := (hasSum_centralBinom_mul_oddHarmonic_div_add_two h1
    (div_ne_zero Real.goldenRatio_ne_zero (by norm_num))).mul_left (φ ^ t / √5)
  have hs2 := (hasSum_centralBinom_mul_oddHarmonic_div_add_two h2
    (div_ne_zero Real.goldenConj_ne_zero (by norm_num))).mul_left (ψ ^ t / √5)
  have hsub := hs1.sub hs2
  change HasSum _ (φ ^ t / √5 * cor23RHS (φ / 8) - ψ ^ t / √5 * cor23RHS (ψ / 8)) at hsub
  have hrhs :
      φ ^ t / √5 * cor23RHS (φ / 8) - ψ ^ t / √5 * cor23RHS (ψ / 8) =
        64 / 9 * (Int.fib (t - 2) : ℝ) -
          √10 / 5 * ((Int.lucas (t - 2) : ℝ) + 2 / 3 * (Int.lucas (t - 5) : ℝ)) * Real.log 2 -
          2 * √2 * ((Int.fib (t - 2) : ℝ) + 2 / 3 * (Int.fib (t - 5) : ℝ)) * Real.log φ -
          2 * √10 / 5 * ((Int.lucas (t - 2) : ℝ) + 8 / 9 * (Int.lucas (t - 5) : ℝ)) := by
    rw [cor23_phi_div_eight, cor23_psi_div_eight, coe_lucas_eq (t - 2), coe_lucas_eq (t - 5),
      Real.coe_intFib_eq, Real.coe_intFib_eq, sqrt10_eq]
    have hL2 := phi_zpow_mul_psi_pow t 2
    have hL5 := phi_zpow_mul_psi_pow t 5
    have hR2 := psi_zpow_mul_phi_pow t 2
    have hR5 := psi_zpow_mul_phi_pow t 5
    simp only [even_two, Even.neg_one_pow, one_mul,
      show (-1 : ℝ) ^ 5 = -1 by norm_num, neg_one_mul] at hL2 hL5 hR2 hR5
    calc _ = (64 / 9 * (φ ^ t * ψ ^ 2 - ψ ^ t * φ ^ 2) -
            √2 * (φ ^ t * ψ ^ 2 + ψ ^ t * φ ^ 2) * Real.log 2 -
            2 / 3 * √2 * (-(φ ^ t * ψ ^ 5) - ψ ^ t * φ ^ 5) * Real.log 2 -
            2 * √2 * (φ ^ t * ψ ^ 2 - ψ ^ t * φ ^ 2) * Real.log φ -
            4 / 3 * √2 * (-(φ ^ t * ψ ^ 5) + ψ ^ t * φ ^ 5) * Real.log φ -
            2 * √2 * (φ ^ t * ψ ^ 2 + ψ ^ t * φ ^ 2) -
            16 / 9 * √2 * (-(φ ^ t * ψ ^ 5) - ψ ^ t * φ ^ 5)) / √5 := by ring
      _ = _ := by
          rw [hL2, hL5, hR2, hR5]
          field_simp [sqrt5_pos.ne']; rw [sqrt5_sq]; ring
  rw [hrhs] at hsub
  refine hsub.congr_fun fun n ↦ ?_
  have hphi_pow : (φ / 8) ^ n = φ ^ n / 8 ^ n := div_pow φ 8 n
  have hpsi_pow : (ψ / 8) ^ n = ψ ^ n / 8 ^ n := div_pow ψ 8 n
  rw [Real.coe_intFib_eq, zpow_add₀ Real.goldenRatio_ne_zero, zpow_add₀ Real.goldenConj_ne_zero,
    zpow_natCast, zpow_natCast, hphi_pow, hpsi_pow]
  simp only [div_eq_mul_inv, mul_inv]; ring

private lemma cor23_tail_bound {x y : ℝ} (hy0 : 0 < y) (hy : y < 1 / 4) (hxy : |x| ≤ y) :
    |(∑' n : ℕ, (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) * x ^ n) -
        ∑ n ∈ range 4,
          (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) * x ^ n| ≤
      cor23RHS y - ∑ n ∈ range 4,
        (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) * y ^ n := by
  let b : ℕ → ℝ := fun n ↦ (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2)
  have hb_nn : ∀ n, 0 ≤ b n := fun n ↦ div_nonneg (mul_nonneg (Nat.cast_nonneg _)
    (Harmonic.oddHarmonic_nonneg n 1)) (by positivity)
  have hy_abs : |y| < 1 / 4 := by rwa [abs_of_pos hy0]
  have hy_sum := hasSum_centralBinom_mul_oddHarmonic_div_add_two hy_abs hy0.ne'
  have hx_abs : |x| < 1 / 4 := hxy.trans_lt hy
  have hx_summable : Summable (fun n ↦ b n * x ^ n) := by
    rcases eq_or_ne x 0 with rfl | hx0
    · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
      have hn0 : n ≠ 0 := by simpa using hn
      simp [zero_pow hn0]
    · exact (hasSum_centralBinom_mul_oddHarmonic_div_add_two hx_abs hx0).summable
  have hx_split := hx_summable.sum_add_tsum_nat_add 4
  have hy_split := hy_sum.summable.sum_add_tsum_nat_add 4
  have hdiff_x : (∑' n, b n * x ^ n) - ∑ n ∈ range 4, b n * x ^ n = ∑' k, b (k + 4) * x ^ (k + 4) :=
    sub_eq_of_eq_add (hx_split.symm.trans (add_comm _ _))
  have hdiff_y : cor23RHS y - ∑ n ∈ range 4, b n * y ^ n = ∑' k, b (k + 4) * y ^ (k + 4) := by
    have : ∑ n ∈ range 4, b n * y ^ n + ∑' k, b (k + 4) * y ^ (k + 4) = cor23RHS y :=
      hy_split.trans hy_sum.tsum_eq
    linarith
  rw [show (∑' n : ℕ, (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) *
      x ^ n) = ∑' n, b n * x ^ n from rfl, hdiff_x, hdiff_y]
  have hsx : Summable (fun k : ℕ ↦ ‖b (k + 4) * x ^ (k + 4)‖) :=
    (summable_nat_add_iff 4).mpr hx_summable.abs
  have hsy : Summable (fun k : ℕ ↦ b (k + 4) * y ^ (k + 4)) :=
    (summable_nat_add_iff 4).mpr hy_sum.summable
  refine (norm_tsum_le_tsum_norm hsx).trans (hsx.tsum_le_tsum (fun k ↦ ?_) hsy)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hb_nn _), abs_pow]
  gcongr
  exact hb_nn _

private lemma log_goldenRatio_bounds : 0.470 < Real.log φ ∧ Real.log φ < 0.483 := by
  have h2_gt : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have h2_lt : Real.log 2 < (0.6931471808 : ℝ) := Real.log_two_lt_d9
  have h5_gt : (2.236 : ℝ) < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have h5_lt : √5 < (2.237 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hphi5 : 11 < φ ^ 5 := by
    have h5eq : φ ^ 5 = 5 * φ + 3 := by
      have h2 := Real.goldenRatio_sq
      calc φ ^ 5 = φ ^ 2 * φ ^ 2 * φ := by ring
        _ = (φ + 1) * (φ + 1) * φ := by rw [h2]
        _ = (φ ^ 2 + 2 * φ + 1) * φ := by ring
        _ = (3 * φ + 2) * φ := by rw [h2]; ring
        _ = 3 * φ ^ 2 + 2 * φ := by ring
        _ = 5 * φ + 3 := by rw [h2]; ring
    rw [h5eq, Real.goldenRatio]; linarith
  have hphi6 : φ ^ 6 < 18 := by
    have h6eq : φ ^ 6 = 8 * φ + 5 := by
      have h2 := Real.goldenRatio_sq
      calc φ ^ 6 = (φ ^ 2) ^ 3 := by ring
        _ = (φ + 1) ^ 3 := by rw [h2]
        _ = φ * φ ^ 2 + 3 * φ ^ 2 + 3 * φ + 1 := by ring
        _ = φ * (φ + 1) + 3 * (φ + 1) + 3 * φ + 1 := by rw [h2]
        _ = φ ^ 2 + 7 * φ + 4 := by ring
        _ = 8 * φ + 5 := by rw [h2]; ring
    rw [h6eq, Real.goldenRatio]; linarith
  have hlb : 3 / 11 ≤ Real.log (φ ^ 5 / 8) := by
    have := Real.one_sub_inv_le_log_of_pos (x := φ ^ 5 / 8) (by positivity)
    rw [inv_div] at this
    have hle : 8 / φ ^ 5 ≤ 8 / 11 := by gcongr
    linarith
  have hub : Real.log (φ ^ 6 / 16) ≤ 1 / 8 := by
    have := Real.log_le_sub_one_of_pos (x := φ ^ 6 / 16) (by positivity)
    linarith
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow,
    show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow] at hlb
  rw [Real.log_div (by positivity) (by norm_num), Real.log_pow,
    show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at hub
  push_cast at hlb hub
  constructor <;> linarith

private lemma cor23_alt_zero_bounds :
    (∑' n : ℕ, (-1 : ℝ) ^ n * (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 *
        (Int.lucas ((n : ℤ) + 0) : ℝ) / (((n : ℝ) + 2) * 8 ^ n)) ≤ 0.11 ∧
    (∑' n : ℕ, (-1 : ℝ) ^ n * (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 *
        (Int.fib ((n : ℤ) + 0) : ℝ) / (((n : ℝ) + 2) * 8 ^ n)) ≤ -0.01 := by
  have h1 : |-φ / 8| < 1 / 4 := by
    rw [neg_div, abs_neg, show φ / 8 = (φ / 2) / 4 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [abs_goldenRatio_div_two_lt_one]
  have h2 : |-ψ / 8| < 1 / 4 := by
    rw [neg_div, abs_neg, show ψ / 8 = (ψ / 2) / 4 by ring, abs_div,
      abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    linarith [abs_goldenConj_div_two_lt_one]
  have hs1 := hasSum_centralBinom_mul_oddHarmonic_div_add_two h1 (by
    rw [neg_div]; exact neg_ne_zero.mpr (div_ne_zero Real.goldenRatio_ne_zero (by norm_num)))
  have hs2 := hasSum_centralBinom_mul_oddHarmonic_div_add_two h2 (by
    rw [neg_div]; exact neg_ne_zero.mpr (div_ne_zero Real.goldenConj_ne_zero (by norm_num)))
  have hphi_bd : |-φ / 8| ≤ 10 / 49 := by
    have h5 : √5 < 111 / 49 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hphi : φ < 80 / 49 := by simp only [Real.goldenRatio]; linarith
    rw [neg_div, abs_neg, abs_of_pos (div_pos Real.goldenRatio_pos (by norm_num))]
    linarith
  have hpsi_bd : |-ψ / 8| ≤ 1 / 8 := by
    have h5 : 2 < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have h5' : √5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
    have hpsi : -1 < ψ := by simp only [Real.goldenConj]; linarith
    rw [neg_div, abs_neg, abs_of_neg (div_neg_of_neg_of_pos Real.goldenConj_neg (by norm_num))]
    linarith
  have htail1 := cor23_tail_bound (y := 10 / 49) (by norm_num) (by norm_num) hphi_bd
  have htail2 := cor23_tail_bound (y := 1 / 8) (by norm_num) (by norm_num) hpsi_bd
  have hS10 : cor23RHS (10 / 49) = 1267 / 900 - 483 / 400 * Real.log (7 / 3) := by
    have h14 : (1 : ℝ) - 4 * (10 / 49 : ℝ) = (3 / 7) ^ 2 := by norm_num
    have hrt : √((3 / 7 : ℝ) ^ 2) = 3 / 7 := Real.sqrt_sq (by norm_num)
    have hrpow : ((3 / 7 : ℝ) ^ 2) ^ (3 / 2 : ℝ) = 27 / 343 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
    have hlog : Real.log (3 / 7 : ℝ) = -Real.log (7 / 3) := by
      rw [← Real.log_inv]; norm_num
    dsimp [cor23RHS]; rw [h14, hrt, hrpow, hlog]; ring
  have hS18 : cor23RHS (1 / 8) = 1 / 9 * (64 - 34 * √2 - 15 * √2 * Real.log 2) := by
    have h := hasSum_centralBinom_mul_oddHarmonic_div_add_two_mul_eight_pow
    have h' := hasSum_centralBinom_mul_oddHarmonic_div_add_two (x := 1 / 8)
      (by norm_num) (by norm_num)
    have hcongr : (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 /
        (((n : ℝ) + 2) * 8 ^ n)) =
        fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) *
          (1 / 8) ^ n := by
      ext n; rw [one_div_pow, div_mul_div_comm, mul_one]
    rw [hcongr] at h
    exact (h'.unique h).trans rfl
  have hlog73 : (0.8359 : ℝ) < Real.log (7 / 3) := by
    have h76 : 1 - 6 / 7 ≤ Real.log (7 / 6 : ℝ) := by
      simpa using Real.one_sub_inv_le_log_of_pos (x := (7 / 6 : ℝ)) (by norm_num)
    have hmul : Real.log (7 / 3 : ℝ) = Real.log 2 + Real.log (7 / 6) := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    linarith [Real.log_two_gt_d9]
  have hc4 : Nat.choose 4 2 = 6 := by decide
  have hc6 : Nat.choose 6 3 = 20 := by decide
  have hsum4_1 : ∑ n ∈ range 4, (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 /
      ((n : ℝ) + 2) * (10 / 49 : ℝ) ^ n = 31940 / 117649 := by
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.centralBinom_eq_two_mul_choose]
    norm_num [oddHarmonic_one_succ, hc4, hc6]
  have hsum4_2 : ∑ n ∈ range 4, (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 /
      ((n : ℝ) + 2) * (1 / 8 : ℝ) ^ n = 243 / 1920 := by
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.centralBinom_eq_two_mul_choose]
    norm_num [oddHarmonic_one_succ, hc4, hc6]
  have h2_gt : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hrt2_gt : (1.414 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hrt5_gt : (2.236 : ℝ) < √5 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have htail1_le : |(∑' n, (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 /
      ((n : ℝ) + 2) * (-φ / 8) ^ n) - ∑ n ∈ range 4, (Nat.centralBinom n : ℝ) *
        Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) * (-φ / 8) ^ n| ≤ 0.128 := by
    rw [hS10, hsum4_1] at htail1; linarith
  have htail2_le : |(∑' n, (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 /
      ((n : ℝ) + 2) * (-ψ / 8) ^ n) - ∑ n ∈ range 4, (Nat.centralBinom n : ℝ) *
        Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) * (-ψ / 8) ^ n| ≤ 0.01 := by
    rw [hS18, hsum4_2] at htail2
    nlinarith
  have hn8 : ∀ (n : ℕ) (z : ℝ), (-z / 8) ^ n = (-1 : ℝ) ^ n * (z ^ n / 8 ^ n) := fun n z ↦ by
    rw [neg_div, neg_eq_neg_one_mul (z / 8), mul_pow, div_pow]
  have h_lucas_sum :
      (∑' n : ℕ, (-1 : ℝ) ^ n * (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 *
          (Int.lucas ((n : ℤ) + 0) : ℝ) / (((n : ℝ) + 2) * 8 ^ n)) =
        (∑' n, (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) *
            (-φ / 8) ^ n) +
        (∑' n, (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) *
            (-ψ / 8) ^ n) := by
    rw [← hs1.summable.tsum_add hs2.summable]
    refine tsum_congr fun n ↦ ?_
    rw [add_zero, coe_lucas_eq, hn8 n φ, hn8 n ψ]
    simp only [zpow_natCast, div_eq_mul_inv, mul_inv]; ring
  have h_fib_sum :
      (∑' n : ℕ, (-1 : ℝ) ^ n * (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 *
          (Int.fib ((n : ℤ) + 0) : ℝ) / (((n : ℝ) + 2) * 8 ^ n)) =
        ((∑' n, (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) *
            (-φ / 8) ^ n) -
          (∑' n, (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) *
            (-ψ / 8) ^ n)) / √5 := by
    rw [← hs1.summable.tsum_sub hs2.summable, ← tsum_div_const]
    refine tsum_congr fun n ↦ ?_
    rw [add_zero, Real.coe_intFib_eq, hn8 n φ, hn8 n ψ]
    simp only [zpow_natCast, div_eq_mul_inv, mul_inv]; ring
  have h4_lucas :
      (∑ n ∈ range 4, (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) *
          (-φ / 8) ^ n) +
        (∑ n ∈ range 4, (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) *
          (-ψ / 8) ^ n) = -3 / 80 := by
    rw [← sum_add_distrib]
    have heq : ∀ n ∈ range 4,
        (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) * (-φ / 8) ^ n +
        (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) * (-ψ / 8) ^ n =
        (-1 : ℝ) ^ n * (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 *
          (Int.lucas (n : ℤ) : ℝ) / (((n : ℝ) + 2) * 8 ^ n) := fun n _ ↦ by
      rw [coe_lucas_eq, hn8 n φ, hn8 n ψ]
      simp only [zpow_natCast, div_eq_mul_inv, mul_inv]; ring
    rw [sum_congr rfl heq]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.centralBinom_eq_two_mul_choose]
    have hL3 : Int.lucas 3 = 4 := by
      have h2 := Int.lucas_add_two 0
      have h3 := Int.lucas_add_two 1
      norm_num [Int.lucas_zero, Int.lucas_one] at h2 h3
      omega
    norm_num [oddHarmonic_one_succ, hL3, hc4, hc6]
  have h4_fib :
      ((∑ n ∈ range 4, (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) *
            (-φ / 8) ^ n) -
          (∑ n ∈ range 4, (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) *
            (-ψ / 8) ^ n)) / √5 = -73 / 960 := by
    rw [← sum_sub_distrib, sum_div]
    have heq : ∀ n ∈ range 4,
        ((Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) * (-φ / 8) ^ n -
        (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) * (-ψ / 8) ^ n) / √5 =
        (-1 : ℝ) ^ n * (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 *
          (Int.fib (n : ℤ) : ℝ) / (((n : ℝ) + 2) * 8 ^ n) := fun n _ ↦ by
      rw [Real.coe_intFib_eq, hn8 n φ, hn8 n ψ]
      simp only [zpow_natCast, div_eq_mul_inv, mul_inv]; ring
    rw [sum_congr rfl heq]
    simp only [sum_range_succ, range_zero, sum_empty, zero_add, Nat.centralBinom_eq_two_mul_choose]
    have hF3 : Int.fib 3 = 2 := by
      have := Int.fib_add_two 1; norm_num at this; exact this
    norm_num [oddHarmonic_one_succ, hF3, hc4, hc6]
  rcases abs_le.mp htail1_le with ⟨_, h1u⟩
  rcases abs_le.mp htail2_le with ⟨h2l, h2u⟩
  have hF_bd : -73 / 960 + 0.138 / √5 ≤ -0.01 := by
    have hdiv : (0.138 : ℝ) / √5 ≤ 0.138 / 2.236 :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hrt5_gt.le
    linarith
  constructor
  · rw [h_lucas_sum]; linarith
  · have hdiv_ub := div_le_div_of_nonneg_right (by linarith :
      (∑' n, (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) * (-φ / 8) ^ n) -
      (∑' n, (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) * (-ψ / 8) ^ n) ≤
      (∑ n ∈ range 4, (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) *
        (-φ / 8) ^ n) -
      (∑ n ∈ range 4, (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 / ((n : ℝ) + 2) *
        (-ψ / 8) ^ n) + 0.138) sqrt5_pos.le
    rw [add_div, h4_fib] at hdiv_ub
    rw [h_fib_sum]; linarith

/-- **Erratum (`Corollary 23`, `L770`)**: the printed alternating Lucas formula (with `n ↦ t` at
`t = 0`) is false. -/
theorem not_cor23_printed_lucas_zero :
    ¬ HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 *
        (Int.lucas ((n : ℤ) + 0) : ℝ) / (((n : ℝ) + 2) * 8 ^ n))
      (64 / 9 * (Int.lucas (0 - 2) : ℝ) -
        √10 * ((Int.fib (0 - 2) : ℝ) + 2 / 3 * (Int.fib (0 - 5) : ℝ)) * Real.log 2 -
        2 * √2 * ((Int.lucas (0 - 2) : ℝ) + 2 / 3 * (Int.lucas (0 - 5) : ℝ)) * Real.log φ -
        2 * √10 * ((Int.fib (0 - 2) : ℝ) + 8 / 9 * (Int.fib (0 - 5) : ℝ))) := by
  intro hprint
  have hval := hprint.tsum_eq
  have hL_le := cor23_alt_zero_bounds.1
  simp only [add_zero, Int.lucas_natCast, Int.cast_natCast] at hL_le
  have hL5 : Int.lucas (-5) = -11 := by
    have hn := Int.lucas_neg_of_odd (by decide : Odd (5 : ℤ))
    have h2 := Int.lucas_add_two 0
    have h3 := Int.lucas_add_two 1
    have h4 := Int.lucas_add_two 2
    have h5 := Int.lucas_add_two 3
    norm_num [Int.lucas_zero, Int.lucas_one] at hn h2 h3 h4 h5; linarith
  have hF5 : Int.fib (-5) = 5 := by
    have := Int.fib_neg_natCast 5
    have h5 : Int.fib 5 = 5 := by decide
    norm_num at this; linarith
  simp only [zero_sub, Int.lucas_neg_two, hL5, hF5] at hval
  norm_num [Int.fib_neg] at hval
  have h2_lt : Real.log 2 < (0.6932 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hphi_gt : (0.470 : ℝ) < Real.log φ := log_goldenRatio_bounds.1
  have hrt2_gt : (1.414 : ℝ) < √2 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hrt10_lt : √10 < (3.163 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have ht1 : √10 * (7 / 3) * Real.log 2 < 3.163 * (7 / 3) * 0.6932 := by
    have h10 : 0 < √10 := by positivity
    have h2p : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith
  have ht2 : 2 * 1.414 * (13 / 3) * 0.470 < 2 * √2 * (13 / 3) * Real.log φ := by
    have h2p : 0 < √2 := by positivity
    nlinarith
  linarith

/-- **Erratum (`Corollary 23`, `L773`)**: the printed alternating Fibonacci formula (with `n ↦ t`
at `t = 0`) is false. -/
theorem not_cor23_printed_fib_zero :
    ¬ HasSum (fun n : ℕ ↦ (-1 : ℝ) ^ n * (Nat.centralBinom n : ℝ) * Harmonic.oddHarmonic n 1 *
        (Int.fib ((n : ℤ) + 0) : ℝ) / (((n : ℝ) + 2) * 8 ^ n))
      (64 / 9 * (Int.fib (0 - 2) : ℝ) -
        √10 / 5 * ((Int.lucas (0 - 2) : ℝ) + 2 / 3 * (Int.lucas (0 - 5) : ℝ)) * Real.log 2 -
        2 * √2 * ((Int.fib (0 - 2) : ℝ) + 2 / 3 * (Int.fib (0 - 5) : ℝ)) * Real.log φ -
        2 * √10 / 5 * ((Int.lucas (0 - 2) : ℝ) + 8 / 9 * (Int.lucas (0 - 5) : ℝ))) := by
  intro hprint
  have hval := hprint.tsum_eq
  have hF_le := cor23_alt_zero_bounds.2
  simp only [add_zero, Int.fib_natCast, Int.cast_natCast] at hF_le
  have hL5 : Int.lucas (-5) = -11 := by
    have hn := Int.lucas_neg_of_odd (by decide : Odd (5 : ℤ))
    have h2 := Int.lucas_add_two 0
    have h3 := Int.lucas_add_two 1
    have h4 := Int.lucas_add_two 2
    have h5 := Int.lucas_add_two 3
    norm_num [Int.lucas_zero, Int.lucas_one] at hn h2 h3 h4 h5; linarith
  have hF5 : Int.fib (-5) = 5 := by
    have := Int.fib_neg_natCast 5
    have h5 : Int.fib 5 = 5 := by decide
    norm_num at this; linarith
  simp only [zero_sub, Int.lucas_neg_two, hL5, hF5] at hval
  norm_num [Int.fib_neg] at hval
  have h2_gt : (0.6931 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hphi_lt : Real.log φ < (0.483 : ℝ) := log_goldenRatio_bounds.2
  have hrt2_lt : √2 < (1.415 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hrt10_gt : (3.162 : ℝ) < √10 := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have ht1 : 3.162 / 5 * (13 / 3) * 0.6931 < √10 / 5 * (13 / 3) * Real.log 2 := by
    have h10 : 0 < √10 := by positivity
    nlinarith
  have ht2 : 2 * √2 * (7 / 3) * Real.log φ < 2 * 1.415 * (7 / 3) * 0.483 := by
    have h2p : 0 < √2 := by positivity
    have hpp : 0 < Real.log φ := by linarith [log_goldenRatio_bounds.1]
    nlinarith
  linarith

end Papers.arxiv_2401_02470
