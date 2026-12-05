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

public import Papers.arxiv_2401_02470.SeriesTools

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Boyadzhiev Generating Functions for Central Binomial and Shifted Harmonic Series

This module formalizes the cited Boyadzhiev generating functions needed across Sections 1, 2, 4,
and 5 of Adegoke, Frontczak, and Goy (*Combinatorial sums, series and integrals involving odd
harmonic numbers*, `arXiv:2401.02470v1`), proved entirely under standard Lean axioms:
* Boyadzhiev's shifted-binomial harmonic generating series `\eqref{eq.rqnwwad}` (`L417`):
  $\sum_{n=0}^\infty \binom{n+p}{n} H_n x^n =
  \frac{1}{(1-x)^{p+1}} \left(H_p - \ln(1-x) - \sum_{k=1}^p \frac{(1-x)^k}{k}\right)$;
* Boyadzhiev's central-binomial harmonic generating functions `\eqref{eq.royfy2s}` (`L138–141`):
  $\sum_{n=0}^\infty \binom{2n}{n} H_n x^n =
  \frac{2}{\sqrt{1 - 4x}} \ln\left(\frac{1 + \sqrt{1 - 4x}}{2\sqrt{1 - 4x}}\right)$ on
  $[-1/4, 1/4)$, and its alternating counterpart
  $\sum_{n=0}^\infty (-1)^{n+1} \binom{2n}{n} H_n x^n =
  \frac{2}{\sqrt{1 + 4x}} \ln\left(\frac{2\sqrt{1 + 4x}}{1 + \sqrt{1 + 4x}}\right)$ on
  $(-1/4, 1/4]$.

## Main declarations

* `Papers.arxiv_2401_02470.hasSum_choose_add_mul_harmonic_mul_pow`
* `Papers.arxiv_2401_02470.hasSum_centralBinom_mul_harmonic_mul_pow`,
  `Papers.arxiv_2401_02470.tendsto_sum_centralBinom_mul_harmonic_mul_pow`,
  `Papers.arxiv_2401_02470.tendsto_sum_neg_one_pow_succ_mul_centralBinom_mul_harmonic`,
  `Papers.arxiv_2401_02470.hasSum_neg_one_pow_succ_mul_centralBinom_mul_harmonic`

## Source correspondence

* Section 1 (`\eqref{eq.royfy2s}`, L138–141) and Section 2 (`\eqref{eq.rqnwwad}`, L417) of
  `arXiv:2401.02470v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_02470

open Filter Finset Real
open scoped BigOperators Topology

/-- Boyadzhiev shifted-binomial harmonic generating series (`Section 2`, `\eqref{eq.rqnwwad}`,
L417): for $p \in \mathbb{N}$ and $|x| < 1$,
$\sum_{n=0}^\infty \binom{n+p}{n} H_n x^n =
\frac{1}{(1-x)^{p+1}} \left(H_p - \ln(1-x) - \sum_{k=1}^p \frac{(1-x)^k}{k}\right)$. -/
theorem hasSum_choose_add_mul_harmonic_mul_pow (p : ℕ) {x : ℝ} (hx : |x| < 1) :
    HasSum (fun n : ℕ ↦ ((n + p).choose n : ℝ) * (harmonic n : ℝ) * x ^ n)
      (((harmonic p : ℝ) - Real.log (1 - x) - ∑ k ∈ Icc 1 p, (1 - x) ^ k / (k : ℝ)) /
        (1 - x) ^ (p + 1)) := by
  have hx1 : 1 - x ≠ 0 := by linarith [abs_lt.mp hx]
  induction p with
  | zero =>
    simpa using hasSum_harmonic_mul_pow hx
  | succ p ih =>
    have hchoose_symm (m q : ℕ) : (m + q).choose m = (m + q).choose q := by
      rw [← Nat.choose_symm (by omega : q ≤ m + q), Nat.add_sub_cancel_right]
    let a : ℕ → ℝ := fun n ↦ ((n + (p + 1)).choose (p + 1) : ℝ) * (harmonic n : ℝ)
    have ha_sum :
        HasSum (fun n ↦ a n * x ^ n)
          ((∑' n, ((n + p).choose p : ℝ) * (harmonic n : ℝ) * x ^ n +
              1 / ((p : ℝ) + 1) * ((1 / (1 - x) ^ (p + 1)) - 1)) / (1 - x)) := by
      have hSp : Summable (fun n ↦ ((n + p).choose p : ℝ) * (harmonic n : ℝ) * x ^ n) :=
        (ih.congr_fun fun n ↦ by rw [hchoose_symm n p]).summable
      have hterm0 :
          HasSum (fun n ↦ (if n = 0 then (0 : ℝ) else
              ((n + p).choose p : ℝ) * ((harmonic n : ℝ) + 1 / ((p : ℝ) + 1))) * x ^ n)
            (∑' n, ((n + p).choose p : ℝ) * (harmonic n : ℝ) * x ^ n +
              1 / ((p : ℝ) + 1) * ((1 / (1 - x) ^ (p + 1)) - 1)) := by
        have h1 : HasSum (fun n ↦ ((n + p).choose p : ℝ) * (harmonic n : ℝ) * x ^ n)
            (∑' n, ((n + p).choose p : ℝ) * (harmonic n : ℝ) * x ^ n) := hSp.hasSum
        have h2' : HasSum (fun n ↦ if n = 0 then (0 : ℝ) else ((n + p).choose p : ℝ) * x ^ n)
            (1 / (1 - x) ^ (p + 1) - 1) := by
          have hs := (hasSum_nat_add_iff' 1).mpr (hasSum_choose_add_mul_pow p hx)
          simp only [sum_range_one, zero_add, Nat.choose_self, Nat.cast_one, pow_zero, mul_one]
            at hs
          refine (hasSum_nat_add_iff' 1).mp ?_
          simp only [sum_range_one, ↓reduceIte, sub_zero]
          refine hs.congr_fun fun m ↦ ?_
          simp only [Nat.add_eq_zero_iff, one_ne_zero, add_comm m 1]
          rfl
        have h2 := h2'.mul_left (1 / ((p : ℝ) + 1))
        refine (h1.add h2).congr_fun fun n ↦ ?_
        rcases n with _ | n
        · simp
        · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
          ring
      have hgeo : HasSum (fun n : ℕ ↦ (1 : ℝ) * x ^ n) (1 - x)⁻¹ := by
        simpa using hasSum_geometric_of_abs_lt_one hx
      have hcp := hasSum_pow_cauchy_product hterm0 hgeo
      rw [← div_eq_mul_inv] at hcp
      refine hcp.congr_fun fun n ↦ ?_
      congr 1
      simp only [mul_one]
      have hid : ∀ n : ℕ,
          (∑ j ∈ range (n + 1), if j = 0 then (0 : ℝ) else
              ((j + p).choose p : ℝ) * ((harmonic j : ℝ) + 1 / ((p : ℝ) + 1))) = a n := by
        intro k
        induction k with
        | zero => simp [a]
        | succ k ihk =>
          rw [sum_range_succ, ihk]
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, a]
          have hpas : ((k + 1 + (p + 1)).choose (p + 1) : ℝ) =
              ((k + 1 + p).choose p : ℝ) + ((k + (p + 1)).choose (p + 1) : ℝ) := by
            have hnat : (k + 1 + (p + 1)).choose (p + 1) =
                (k + 1 + p).choose p + (k + (p + 1)).choose (p + 1) := by
              rw [show k + 1 + (p + 1) = (k + 1 + p) + 1 by omega,
                show k + (p + 1) = k + 1 + p by omega]
              exact Nat.choose_succ_succ (k + 1 + p) p
            exact_mod_cast hnat
          have hrec : ((k + 1 + p).choose (p + 1) : ℝ) * ((p : ℝ) + 1) =
              ((k + 1 + p).choose p : ℝ) * ((k : ℝ) + 1) := by
            have hn := Nat.choose_succ_right_eq (k + 1 + p) p
            rw [show k + 1 + p - p = k + 1 by omega] at hn
            have hnR : ((k + 1 + p).choose (p + 1) : ℝ) * ((p + 1 : ℕ) : ℝ) =
                ((k + 1 + p).choose p : ℝ) * ((k + 1 : ℕ) : ℝ) := by exact_mod_cast hn
            push_cast at hnR; exact hnR
          rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, hpas]
          have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
          have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
          have hdiv : ((k + 1 + p).choose p : ℝ) / ((p : ℝ) + 1) =
              ((k + 1 + p).choose (p + 1) : ℝ) / ((k : ℝ) + 1) := by
            rw [div_eq_div_iff hp1 hk1]
            exact hrec.symm
          have h_eq : ((k + 1 + p).choose (p + 1) : ℝ) = ((k + (p + 1)).choose (p + 1) : ℝ) := by
            exact_mod_cast (by congr 1; omega :
              (k + 1 + p).choose (p + 1) = (k + (p + 1)).choose (p + 1))
          push_cast
          rw [← h_eq]
          set A : ℝ := ((k + 1 + p).choose p : ℝ)
          set B : ℝ := ((k + 1 + p).choose (p + 1) : ℝ)
          set H : ℝ := (harmonic k : ℝ)
          change B * H + A * (H + ((k : ℝ) + 1)⁻¹ + 1 / ((p : ℝ) + 1)) =
            (A + B) * (H + ((k : ℝ) + 1)⁻¹)
          have hAB : A / ((p : ℝ) + 1) = B / ((k : ℝ) + 1) := hdiv
          have halg : B * H + A * (H + ((k : ℝ) + 1)⁻¹ + 1 / ((p : ℝ) + 1)) -
              (A + B) * (H + ((k : ℝ) + 1)⁻¹) =
              A / ((p : ℝ) + 1) - B / ((k : ℝ) + 1) := by ring
          linarith [halg, hAB]
      exact (hid n).symm
    have hSp_eq :
        ∑' n, ((n + p).choose p : ℝ) * (harmonic n : ℝ) * x ^ n =
          ((harmonic p : ℝ) - Real.log (1 - x) - ∑ k ∈ Icc 1 p, (1 - x) ^ k / (k : ℝ)) /
            (1 - x) ^ (p + 1) := by
      have h1 := ih.congr_fun fun n ↦ by rw [hchoose_symm n p]
      exact h1.tsum_eq
    rw [hSp_eq] at ha_sum
    have ha_sum' :
        HasSum (fun n ↦ ((n + (p + 1)).choose n : ℝ) * (harmonic n : ℝ) * x ^ n)
          ((((harmonic p : ℝ) - Real.log (1 - x) - ∑ k ∈ Icc 1 p, (1 - x) ^ k / (k : ℝ)) /
              (1 - x) ^ (p + 1) + 1 / ((p : ℝ) + 1) * ((1 / (1 - x) ^ (p + 1)) - 1)) /
            (1 - x)) := by
      refine ha_sum.congr_fun fun n ↦ ?_
      dsimp [a]
      rw [hchoose_symm n (p + 1)]
    have hsum_step :
        ∑ k ∈ Icc 1 (p + 1), (1 - x) ^ k / (k : ℝ) =
          (∑ k ∈ Icc 1 p, (1 - x) ^ k / (k : ℝ)) + (1 - x) ^ (p + 1) / ((p : ℝ) + 1) := by
      rw [sum_Icc_succ_top (by omega)]; push_cast; ring
    have hrhs_eq :
        (((harmonic p : ℝ) - Real.log (1 - x) - ∑ k ∈ Icc 1 p, (1 - x) ^ k / (k : ℝ)) /
            (1 - x) ^ (p + 1) + 1 / ((p : ℝ) + 1) * ((1 / (1 - x) ^ (p + 1)) - 1)) /
          (1 - x) =
        ((harmonic (p + 1) : ℝ) - Real.log (1 - x) -
            ∑ k ∈ Icc 1 (p + 1), (1 - x) ^ k / (k : ℝ)) /
          (1 - x) ^ (p + 1 + 1) := by
      rw [hsum_step, harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast]
      push_cast
      have hp1 : (p : ℝ) + 1 ≠ 0 := by positivity
      have hxpow : (1 - x) ^ (p + 1) ≠ 0 := pow_ne_zero (p + 1) hx1
      rw [show p + 1 + 1 = (p + 1) + 1 by ring, pow_succ]
      field_simp [hx1, hp1, hxpow]
      ring
    rwa [hrhs_eq] at ha_sum'

/-- Boyadzhiev generating series (`Section 1`, `\eqref{eq.royfy2s}` first formula, interior):
$\sum_{n=0}^\infty \binom{2n}{n} H_n x^n =
\frac{2}{\sqrt{1 - 4x}} \ln\left(\frac{1 + \sqrt{1 - 4x}}{2\sqrt{1 - 4x}}\right)$
for $|x| < 1/4$. -/
theorem hasSum_centralBinom_mul_harmonic_mul_pow {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦ (Nat.centralBinom n : ℝ) * (harmonic n : ℝ) * x ^ n)
      (2 / Real.sqrt (1 - 4 * x) *
        Real.log ((1 + Real.sqrt (1 - 4 * x)) / (2 * Real.sqrt (1 - 4 * x)))) := by
  have hx14 : x ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4) := by
    rcases abs_lt.mp hx with ⟨hl, hr⟩
    exact ⟨by linarith, hr⟩
  let f : ℕ → ℝ → ℝ := fun n y ↦ (Nat.centralBinom n : ℝ) * (harmonic n : ℝ) * y ^ n
  let g : ℕ → ℝ → ℝ := fun n y ↦
    if n = 0 then 0 else (n : ℝ) * (Nat.centralBinom n : ℝ) * (harmonic n : ℝ) * y ^ (n - 1)
  let B : ℝ → ℝ := fun y ↦ ∑' n : ℕ, f n y
  have hsum_f : ∀ y ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4), Summable (fun n ↦ f n y) := by
    intro y hy
    have hy_abs : |y| < 1 / 4 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
    set r : ℝ := (|y| + 1 / 4) / 2
    have hr_pos : 0 < r := by positivity
    have hr14 : r < 1 / 4 := by simp only [r]; linarith
    have h4r : 4 * r < 1 := by linarith
    have hmaj : Summable (fun n : ℕ ↦ ((n : ℝ) + 1) * (4 * r) ^ n) := by
      have hs : HasSum (fun n : ℕ ↦ ((n + 1).choose 1 : ℝ) * (4 * r) ^ n)
          (1 / (1 - 4 * r) ^ (1 + 1)) :=
        hasSum_choose_add_mul_pow 1 (by rw [abs_of_nonneg (by positivity)]; exact h4r)
      exact hs.summable.congr fun n ↦ by simp
    refine hmaj.of_norm_bounded fun n ↦ ?_
    dsimp [f]
    rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
      abs_of_nonneg (harmonic_nonneg n), abs_pow]
    have hcb : (Nat.centralBinom n : ℝ) ≤ 4 ^ n := by exact_mod_cast Nat.centralBinom_le_four_pow n
    have hHn_nn : 0 ≤ (harmonic n : ℝ) := harmonic_nonneg n
    have hHn : (harmonic n : ℝ) ≤ (n : ℝ) + 1 := by
      rw [← Harmonic.genHarmonic_one]
      calc Harmonic.genHarmonic n 1 ≤ Harmonic.genHarmonic n 0 :=
            Harmonic.genHarmonic_anti_right n zero_le_one
        _ = (n : ℝ) := Harmonic.genHarmonic_zero n
        _ ≤ (n : ℝ) + 1 := by linarith
    have hyr : |y| ^ n ≤ r ^ n := pow_le_pow_left₀ (abs_nonneg y) (by simp only [r]; linarith) n
    calc (Nat.centralBinom n : ℝ) * (harmonic n : ℝ) * |y| ^ n
        ≤ 4 ^ n * ((n : ℝ) + 1) * r ^ n := by gcongr
      _ = ((n : ℝ) + 1) * (4 * r) ^ n := by rw [mul_pow]; ring
  let uOf : ℝ → ℕ → ℝ := fun r n ↦
    if n = 0 then 0 else (((n : ℝ) ^ 2 + (n : ℝ)) * (4 * r) ^ (n - 1) * 4)
  have huOf_sum : ∀ {r : ℝ}, 0 ≤ r → r < 1 / 4 → Summable (uOf r) := by
    intro r hr0 hr14
    have h4r : 4 * r < 1 := by linarith
    have h2 : Summable (fun m : ℕ ↦ ((m + 2).choose 2 : ℝ) * (4 * r) ^ m) :=
      (hasSum_choose_add_mul_pow 2 (by rw [abs_of_nonneg (by positivity)]; exact h4r)).summable
    have h1 : Summable (fun m : ℕ ↦ ((m + 1).choose 1 : ℝ) * (4 * r) ^ m) :=
      (hasSum_choose_add_mul_pow 1 (by rw [abs_of_nonneg (by positivity)]; exact h4r)).summable
    have hshift : Summable (fun m : ℕ ↦ uOf r (m + 1)) := by
      refine ((h2.mul_left 8).add (h1.mul_left 4)).of_nonneg_of_le (fun m ↦ by
        dsimp [uOf]; positivity) fun m ↦ ?_
      dsimp [uOf]
      have hc2 : ((m + 2).choose 2 : ℝ) = ((m : ℝ) + 2) * ((m : ℝ) + 1) / 2 := by
        have hnat : (m + 2).choose 2 * 2 = (m + 2) * (m + 1) := by
          rw [Nat.choose_two_right, show m + 2 - 1 = m + 1 by omega, mul_comm (m + 2) (m + 1)]
          exact Nat.div_mul_cancel (Nat.even_mul_succ_self (m + 1)).two_dvd
        have hR : ((m + 2).choose 2 : ℝ) * 2 = ((m + 2 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hR; linarith
      have hc1 : ((m + 1).choose 1 : ℝ) = (m : ℝ) + 1 := by simp
      rw [hc2, hc1]
      have hpow_nn : 0 ≤ (4 * r) ^ m := by positivity
      have hpoly : (((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ)) * 4 ≤
          8 * (((m : ℝ) + 2) * ((m : ℝ) + 1) / 2) + 4 * ((m : ℝ) + 1) := by
        push_cast; nlinarith
      nlinarith
    exact (summable_nat_add_iff 1).mp hshift
  have hbdOf : ∀ {r : ℝ} (n : ℕ) {z : ℝ}, |z| ≤ r → ‖g n z‖ ≤ uOf r n := by
    intro r n z hz_abs
    dsimp [g, uOf]
    rcases n with _ | m
    · simp
    · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel_right]
      rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
        abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (harmonic_nonneg _), abs_pow]
      have hr0 : 0 ≤ r := (abs_nonneg z).trans hz_abs
      have hcb : (Nat.centralBinom (m + 1) : ℝ) ≤ 4 ^ (m + 1) := by
        exact_mod_cast Nat.centralBinom_le_four_pow (m + 1)
      have hHn_nn : 0 ≤ (harmonic (m + 1) : ℝ) := harmonic_nonneg _
      have hHn : (harmonic (m + 1) : ℝ) ≤ (m : ℝ) + 2 := by
        rw [← Harmonic.genHarmonic_one]
        calc Harmonic.genHarmonic (m + 1) 1 ≤ Harmonic.genHarmonic (m + 1) 0 :=
              Harmonic.genHarmonic_anti_right (m + 1) zero_le_one
          _ = (m : ℝ) + 1 := by rw [Harmonic.genHarmonic_zero]; push_cast; ring
          _ ≤ (m : ℝ) + 2 := by linarith
      have hzr : |z| ^ m ≤ r ^ m := pow_le_pow_left₀ (abs_nonneg z) hz_abs m
      have h4p : (4 : ℝ) ^ (m + 1) = 4 ^ m * 4 := by rw [pow_succ]
      have h12 : ((m + 1 : ℕ) : ℝ) * ((m : ℝ) + 2) ≤
          ((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ) := by
        push_cast; nlinarith
      calc ((m + 1 : ℕ) : ℝ) * (Nat.centralBinom (m + 1) : ℝ) *
            (harmonic (m + 1) : ℝ) * |z| ^ m
          ≤ ((m + 1 : ℕ) : ℝ) * 4 ^ (m + 1) * ((m : ℝ) + 2) * r ^ m := by gcongr
        _ = (((m + 1 : ℕ) : ℝ) * ((m : ℝ) + 2)) * (4 * r) ^ m * 4 := by
            rw [h4p, mul_pow]; ring
        _ ≤ (((m + 1 : ℕ) : ℝ) ^ 2 + ((m + 1 : ℕ) : ℝ)) * (4 * r) ^ m * 4 := by gcongr
  have hderiv_B : ∀ y ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4), HasDerivAt B (∑' n : ℕ, g n y) y := by
    intro y hy
    have hy_abs : |y| < 1 / 4 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
    set r : ℝ := (|y| + 1 / 4) / 2
    have hr_pos : 0 < r := by positivity
    have hr14 : r < 1 / 4 := by simp only [r]; linarith
    have hy_mem : y ∈ Set.Ioo (-r) r := abs_lt.mp (by simp only [r]; linarith)
    have hd_all : ∀ n z, z ∈ Set.Ioo (-r) r → HasDerivAt (f n) (g n z) z := fun n z _ ↦ by
      dsimp [f, g]
      rcases n with _ | m
      · simpa using hasDerivAt_const z (0 : ℝ)
      · simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
          Nat.add_sub_cancel_right]
        have hd := ((hasDerivAt_id z).pow (m + 1)).const_mul
          ((Nat.centralBinom (m + 1) : ℝ) * (harmonic (m + 1) : ℝ))
        refine hd.congr_deriv ?_
        simp only [Nat.add_sub_cancel_right, id_eq, mul_one]
        push_cast; ring
    exact hasDerivAt_tsum_of_isPreconnected (huOf_sum hr_pos.le hr14) isOpen_Ioo
      isPreconnected_Ioo hd_all (fun n z hz ↦ hbdOf n (abs_lt.mpr hz).le)
      hy_mem (hsum_f y hy) hy_mem
  have hsum_cb_succ : ∀ y ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4),
      HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) * y ^ n)
        (4 / ((1 + Real.sqrt (1 - 4 * y)) * Real.sqrt (1 - 4 * y))) := by
    intro y hy
    have hy_abs : |y| < 1 / 4 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
    have hy_pos : 0 < 1 - 4 * y := by linarith [hy.2]
    have hrt_pos : 0 < Real.sqrt (1 - 4 * y) := Real.sqrt_pos.mpr hy_pos
    rcases eq_or_ne y 0 with rfl | hy0
    · norm_num [Nat.centralBinom_eq_two_mul_choose]
      have h0 : HasSum (fun n : ℕ ↦ if n = 0 then (2 : ℝ) else 0) 2 :=
        hasSum_single 0 fun n hn ↦ ite_eq_right hn
      refine h0.congr_fun fun n ↦ ?_
      rcases n with _ | m
      · norm_num [Nat.centralBinom_eq_two_mul_choose]
      · simp
    · have hbase := hasSum_centralBinom_mul_pow hy_abs
      have hshift := (hasSum_nat_add_iff' 1).mpr hbase
      simp only [sum_range_one, Nat.centralBinom_zero, Nat.cast_one, pow_zero, mul_one] at hshift
      have hdiv := hshift.div_const y
      have hdiv' :
          HasSum (fun n : ℕ ↦ (Nat.centralBinom (n + 1) : ℝ) * y ^ n)
            ((1 / Real.sqrt (1 - 4 * y) - 1) / y) := by
        refine hdiv.congr_fun fun n ↦ ?_
        rw [pow_succ, ← mul_assoc, mul_div_cancel_right₀ _ hy0]
      have hsq : Real.sqrt (1 - 4 * y) ^ 2 = 1 - 4 * y := Real.sq_sqrt hy_pos.le
      have hne1 : 1 + Real.sqrt (1 - 4 * y) ≠ 0 := by positivity
      have hrhs_eq : (1 / Real.sqrt (1 - 4 * y) - 1) / y =
          4 / ((1 + Real.sqrt (1 - 4 * y)) * Real.sqrt (1 - 4 * y)) := by
        field_simp [hy0, hrt_pos.ne', hne1]
        nlinarith [hsq]
      rwa [hrhs_eq] at hdiv'
  have hRHS_diff : ∀ y ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4),
      HasDerivAt (fun z : ℝ ↦
        2 * Real.log ((1 + Real.sqrt (1 - 4 * z)) / (2 * Real.sqrt (1 - 4 * z))))
        (4 / ((1 - 4 * y) * (1 + Real.sqrt (1 - 4 * y)))) y := by
    intro y hy
    have hy_pos : 0 < 1 - 4 * y := by linarith [hy.2]
    have hrt_pos : 0 < Real.sqrt (1 - 4 * y) := Real.sqrt_pos.mpr hy_pos
    have hlin : HasDerivAt (fun z : ℝ ↦ 1 - 4 * z) (-4) y := by
      simpa using ((hasDerivAt_id y).const_mul 4).const_sub 1
    have hsqrt :
        HasDerivAt (fun z : ℝ ↦ Real.sqrt (1 - 4 * z)) (-2 / Real.sqrt (1 - 4 * y)) y := by
      refine (Real.hasDerivAt_sqrt hy_pos.ne' |>.comp y hlin).congr_deriv ?_
      ring
    have hnum :
        HasDerivAt (fun z : ℝ ↦ 1 + Real.sqrt (1 - 4 * z)) (-2 / Real.sqrt (1 - 4 * y)) y := by
      simpa using hsqrt.const_add 1
    have hden :
        HasDerivAt (fun z : ℝ ↦ 2 * Real.sqrt (1 - 4 * z)) (-4 / Real.sqrt (1 - 4 * y)) y := by
      refine (hsqrt.const_mul 2).congr_deriv ?_
      ring
    have hquot := hnum.div hden (mul_ne_zero two_ne_zero hrt_pos.ne')
    have hq_pos : 0 < (1 + Real.sqrt (1 - 4 * y)) / (2 * Real.sqrt (1 - 4 * y)) := by positivity
    have hlog := (hquot.log hq_pos.ne').const_mul 2
    refine hlog.congr_deriv ?_
    have hsq : Real.sqrt (1 - 4 * y) ^ 2 = 1 - 4 * y := Real.sq_sqrt hy_pos.le
    have hne1 : 1 + Real.sqrt (1 - 4 * y) ≠ 0 := by positivity
    change 2 * ((-2 / Real.sqrt (1 - 4 * y) * (2 * Real.sqrt (1 - 4 * y)) -
        (1 + Real.sqrt (1 - 4 * y)) * (-4 / Real.sqrt (1 - 4 * y))) /
      (2 * Real.sqrt (1 - 4 * y)) ^ 2 /
      ((1 + Real.sqrt (1 - 4 * y)) / (2 * Real.sqrt (1 - 4 * y)))) =
      4 / ((1 - 4 * y) * (1 + Real.sqrt (1 - 4 * y)))
    field_simp [hrt_pos.ne', hy_pos.ne', hne1]
    nlinarith [hsq]
  have hsum_g : ∀ y ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4), Summable (fun n ↦ g n y) := by
    intro y hy
    have hy_abs : |y| < 1 / 4 := abs_lt.mpr ⟨by linarith [hy.1], hy.2⟩
    set r : ℝ := (|y| + 1 / 4) / 2
    have hr_pos : 0 < r := by positivity
    have hr14 : r < 1 / 4 := by simp only [r]; linarith
    have hyr : |y| ≤ r := by simp only [r]; linarith
    exact (huOf_sum hr_pos.le hr14).of_norm_bounded fun n ↦ hbdOf n hyr
  have hode : ∀ y ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4),
      (1 - 4 * y) * (∑' n : ℕ, g n y) - 2 * B y =
        4 / ((1 + Real.sqrt (1 - 4 * y)) * Real.sqrt (1 - 4 * y)) := by
    intro y hy
    have hg_sum : HasSum (fun n ↦ g n y) (∑' n, g n y) := (hsum_g y hy).hasSum
    have hf_sum : HasSum (fun n ↦ f n y) (B y) := (hsum_f y hy).hasSum
    have hg_shift : HasSum (fun m : ℕ ↦ g (m + 1) y) (∑' n : ℕ, g n y) := by
      have hs := (hasSum_nat_add_iff' 1).mpr hg_sum
      simpa [g] using hs
    have h_shift : HasSum (fun m : ℕ ↦ -4 * ((m + 1 : ℕ) : ℝ) * (Nat.centralBinom (m + 1) : ℝ) *
        (harmonic (m + 1) : ℝ) * y ^ (m + 1)) (-4 * y * ∑' n, g n y) := by
      refine (hg_shift.mul_left (-4 * y)).congr_fun fun m ↦ ?_
      dsimp [g]
      rw [pow_succ]
      ring
    have h_shift_n : HasSum (fun n : ℕ ↦ -4 * (n : ℝ) * (Nat.centralBinom n : ℝ) *
        (harmonic n : ℝ) * y ^ n) (-4 * y * ∑' n, g n y) := by
      refine (hasSum_nat_add_iff' 1).mp ?_
      simp only [sum_range_one, Nat.cast_zero, mul_zero, zero_mul, pow_zero, sub_zero]
      refine h_shift.congr_fun fun _ ↦ rfl
    have hcomb := (hg_shift.add h_shift_n).add (hf_sum.mul_left (-2))
    have hterm :
        (fun n ↦ g (n + 1) y + -4 * (n : ℝ) * (Nat.centralBinom n : ℝ) * (harmonic n : ℝ) * y ^ n +
            -2 * f n y) =
          fun n ↦ (Nat.centralBinom (n + 1) : ℝ) * y ^ n := by
      ext n
      dsimp [f, g]
      have hrec : ((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) =
          2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ) := by
        exact_mod_cast Nat.succ_mul_centralBinom_succ n
      rw [harmonic_succ, Rat.cast_add, Rat.cast_inv, Rat.cast_natCast, mul_add]
      have hn1 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
      have hdiv : ((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) * (((n + 1 : ℕ) : ℝ))⁻¹ =
          (Nat.centralBinom (n + 1) : ℝ) := by
        rw [mul_right_comm, mul_inv_cancel₀ hn1, one_mul]
      calc (((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) * (harmonic n : ℝ) +
              ((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) * (((n + 1 : ℕ) : ℝ))⁻¹) *
              y ^ n +
            -4 * (n : ℝ) * (Nat.centralBinom n : ℝ) * (harmonic n : ℝ) * y ^ n +
            -2 * ((Nat.centralBinom n : ℝ) * (harmonic n : ℝ) * y ^ n)
          = ((((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) -
                2 * (2 * (n : ℝ) + 1) * (Nat.centralBinom n : ℝ)) * (harmonic n : ℝ) +
              ((n + 1 : ℕ) : ℝ) * (Nat.centralBinom (n + 1) : ℝ) * (((n + 1 : ℕ) : ℝ))⁻¹) *
              y ^ n := by ring
        _ = (Nat.centralBinom (n + 1) : ℝ) * y ^ n := by
            nth_rw 1 [hrec]
            rw [sub_self, zero_mul, zero_add, hdiv]
    rw [hterm] at hcomb
    have heq := hcomb.unique (hsum_cb_succ y hy)
    linarith
  let F : ℝ → ℝ := fun z ↦
    Real.sqrt (1 - 4 * z) * B z -
      2 * Real.log ((1 + Real.sqrt (1 - 4 * z)) / (2 * Real.sqrt (1 - 4 * z)))
  have hF_deriv : ∀ y ∈ Set.Ioo (-1 / 4 : ℝ) (1 / 4), HasDerivAt F 0 y := by
    intro y hy
    have hy_pos : 0 < 1 - 4 * y := by linarith [hy.2]
    have hrt_pos : 0 < Real.sqrt (1 - 4 * y) := Real.sqrt_pos.mpr hy_pos
    have hlin : HasDerivAt (fun z : ℝ ↦ 1 - 4 * z) (-4) y := by
      simpa using ((hasDerivAt_id y).const_mul 4).const_sub 1
    have hsqrt :
        HasDerivAt (fun z : ℝ ↦ Real.sqrt (1 - 4 * z)) (-2 / Real.sqrt (1 - 4 * y)) y := by
      refine (Real.hasDerivAt_sqrt hy_pos.ne' |>.comp y hlin).congr_deriv ?_
      ring
    have hmul := hsqrt.mul (hderiv_B y hy)
    have hF := hmul.sub (hRHS_diff y hy)
    refine hF.congr_deriv ?_
    have hsq : Real.sqrt (1 - 4 * y) ^ 2 = 1 - 4 * y := Real.sq_sqrt hy_pos.le
    have h1rt : 1 + Real.sqrt (1 - 4 * y) ≠ 0 := by positivity
    have hode_y := hode y hy
    have hL : (-2 / Real.sqrt (1 - 4 * y)) * B y + Real.sqrt (1 - 4 * y) * (∑' n, g n y) =
        4 / ((1 - 4 * y) * (1 + Real.sqrt (1 - 4 * y))) := by
      have h1 : (-2 / Real.sqrt (1 - 4 * y)) * B y + Real.sqrt (1 - 4 * y) * (∑' n, g n y) =
          ((1 - 4 * y) * (∑' n, g n y) - 2 * B y) / Real.sqrt (1 - 4 * y) := by
        field_simp [hrt_pos.ne']
        rw [hsq]
        ring
      rw [h1, hode_y]
      field_simp [hrt_pos.ne', hy_pos.ne', h1rt]
      nlinarith [hsq]
    linarith [hL]
  have hconst : F x = F 0 := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun y hy ↦ (hF_deriv y hy).differentiableAt.differentiableWithinAt)
    (fun y hy ↦ (hF_deriv y hy).deriv) hx14 ⟨by norm_num, by norm_num⟩
  have hF0 : F 0 = 0 := by
    have hB0 : B 0 = 0 := by
      refine (hasSum_zero.congr_fun fun n ↦ ?_).tsum_eq
      rcases n with _ | m
      · simp [f]
      · simp [f, zero_pow (Nat.succ_ne_zero m)]
    simp [F, hB0]
  rw [hF0] at hconst
  have hx_pos : 0 < 1 - 4 * x := by linarith [hx14.2]
  have hrt_pos : 0 < Real.sqrt (1 - 4 * x) := Real.sqrt_pos.mpr hx_pos
  have hBx : B x = 2 / Real.sqrt (1 - 4 * x) *
      Real.log ((1 + Real.sqrt (1 - 4 * x)) / (2 * Real.sqrt (1 - 4 * x))) := by
    have heq : Real.sqrt (1 - 4 * x) * B x =
        2 * Real.log ((1 + Real.sqrt (1 - 4 * x)) / (2 * Real.sqrt (1 - 4 * x))) := by
      dsimp [F] at hconst; linarith
    calc B x = (Real.sqrt (1 - 4 * x) * B x) / Real.sqrt (1 - 4 * x) := by
          field_simp [hrt_pos.ne']
      _ = 2 / Real.sqrt (1 - 4 * x) *
          Real.log ((1 + Real.sqrt (1 - 4 * x)) / (2 * Real.sqrt (1 - 4 * x))) := by
          rw [heq]; ring
  rw [← hBx]
  exact (hsum_f x hx14).hasSum

/-- Boyadzhiev generating series on `[-1/4, 1/4)` (`Section 1`, `\eqref{eq.royfy2s}` first
equation, including conditional convergence at $x = -1/4$). -/
theorem tendsto_sum_centralBinom_mul_harmonic_mul_pow {x : ℝ}
    (hx : x ∈ Set.Ico (-1 / 4 : ℝ) (1 / 4)) :
    Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, (Nat.centralBinom n : ℝ) * (harmonic n : ℝ) * x ^ n)
      atTop
      (𝓝 (2 / Real.sqrt (1 - 4 * x) *
        Real.log ((1 + Real.sqrt (1 - 4 * x)) / (2 * Real.sqrt (1 - 4 * x))))) := by
  rcases eq_or_lt_of_le hx.1 with rfl | hgt
  · have hlim :
        Tendsto (fun N : ℕ ↦ ∑ n ∈ range N, (-1 : ℝ) ^ n *
            (Real.centralBinomHalf n * (harmonic n : ℝ)))
          atTop
          (𝓝 (2 / Real.sqrt (1 - 4 * (-1 / 4 : ℝ)) *
            Real.log ((1 + Real.sqrt (1 - 4 * (-1 / 4 : ℝ))) /
              (2 * Real.sqrt (1 - 4 * (-1 / 4 : ℝ)))))) := by
      refine tendsto_sum_alternating_mul_pow_one (N₀ := 3)
        antitoneOn_centralBinomHalf_mul_harmonic
        (fun k _ ↦ mul_nonneg (Real.centralBinomHalf_pos k).le (harmonic_nonneg k))
        tendsto_centralBinomHalf_mul_harmonic_atTop
        (g := fun r ↦ 2 / Real.sqrt (1 + r) *
          Real.log ((1 + Real.sqrt (1 + r)) / (2 * Real.sqrt (1 + r))))
        (fun r hr ↦ ?_) ?_
      · have hr_abs : |-(r / 4)| < 1 / 4 := by
          rw [abs_neg, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg hr.1]
          linarith [hr.2]
        have hb := hasSum_centralBinom_mul_harmonic_mul_pow hr_abs
        rw [show 1 - 4 * -(r / 4) = 1 + r by ring] at hb
        refine hb.congr_fun fun k ↦ ?_
        rw [Real.centralBinomHalf_def, show -(r / 4) = (-1 : ℝ) * r / 4 by ring, div_pow, mul_pow]
        ring
      · have hcont : ContinuousAt
            (fun r : ℝ ↦ 2 / Real.sqrt (1 + r) *
              Real.log ((1 + Real.sqrt (1 + r)) / (2 * Real.sqrt (1 + r)))) 1 := by
          have hpos : (0 : ℝ) < 1 + 1 := by norm_num
          have hrt : (0 : ℝ) < Real.sqrt (1 + 1) := Real.sqrt_pos.mpr hpos
          refine ContinuousAt.mul (continuousAt_const.div
              (Real.continuous_sqrt.continuousAt.comp
                (continuous_const.add continuous_id).continuousAt)
              hrt.ne') ?_
          refine Real.continuousAt_log (by positivity) |>.comp ?_
          exact ContinuousAt.div
            (continuousAt_const.add (Real.continuous_sqrt.continuousAt.comp
              (continuous_const.add continuous_id).continuousAt))
            (continuousAt_const.mul (Real.continuous_sqrt.continuousAt.comp
              (continuous_const.add continuous_id).continuousAt))
            (by positivity)
        have hev := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio (1 : ℝ)))
        simpa [show (1 : ℝ) - 4 * (-1 / 4 : ℝ) = 1 + 1 by norm_num] using hev
    refine hlim.congr fun N ↦ sum_congr rfl fun n _ ↦ ?_
    rw [Real.centralBinomHalf_def, show (-1 / 4 : ℝ) = (-1 : ℝ) / 4 by norm_num, div_pow]
    ring
  · have hgt' : -(1 / 4 : ℝ) < x := by linarith
    exact (hasSum_centralBinom_mul_harmonic_mul_pow (abs_lt.mpr ⟨hgt', hx.2⟩)).tendsto_sum_nat

/-- Alternating Boyadzhiev generating series (`Section 1`, `\eqref{eq.royfy2s}` second formula):
$\sum_{n=0}^\infty (-1)^{n+1} \binom{2n}{n} H_n x^n =
\frac{2}{\sqrt{1 + 4x}} \ln\left(\frac{2\sqrt{1 + 4x}}{1 + \sqrt{1 + 4x}}\right)$ on
$x \in (-1/4, 1/4]$. -/
theorem tendsto_sum_neg_one_pow_succ_mul_centralBinom_mul_harmonic {x : ℝ}
    (hx : x ∈ Set.Ioc (-1 / 4 : ℝ) (1 / 4)) :
    Tendsto (fun N : ℕ ↦
        ∑ n ∈ range N, (-1 : ℝ) ^ (n + 1) * (Nat.centralBinom n : ℝ) * (harmonic n : ℝ) * x ^ n)
      atTop
      (𝓝 (2 / Real.sqrt (1 + 4 * x) *
        Real.log ((2 * Real.sqrt (1 + 4 * x)) / (1 + Real.sqrt (1 + 4 * x))))) := by
  have hx' : -x ∈ Set.Ico (-1 / 4 : ℝ) (1 / 4) := ⟨by linarith [hx.2], by linarith [hx.1]⟩
  have h1 := (tendsto_sum_centralBinom_mul_harmonic_mul_pow hx').neg
  have hpos : 0 < 1 + 4 * x := by linarith [hx.1]
  have hrt : 0 < Real.sqrt (1 + 4 * x) := Real.sqrt_pos.mpr hpos
  have hrhs :
      -(2 / Real.sqrt (1 - 4 * -x) *
          Real.log ((1 + Real.sqrt (1 - 4 * -x)) / (2 * Real.sqrt (1 - 4 * -x)))) =
        2 / Real.sqrt (1 + 4 * x) *
          Real.log ((2 * Real.sqrt (1 + 4 * x)) / (1 + Real.sqrt (1 + 4 * x))) := by
    rw [show 1 - 4 * -x = 1 + 4 * x by ring, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity)]
    ring
  rw [hrhs] at h1
  refine h1.congr fun N ↦ ?_
  rw [← sum_neg_distrib]
  refine sum_congr rfl fun n _ ↦ ?_
  rw [pow_succ (-1 : ℝ) n, neg_eq_neg_one_mul x, mul_pow]
  ring

/-- Alternating Boyadzhiev `HasSum` version on $|x| < 1/4$. -/
theorem hasSum_neg_one_pow_succ_mul_centralBinom_mul_harmonic {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun n : ℕ ↦
        (-1 : ℝ) ^ (n + 1) * (Nat.centralBinom n : ℝ) * (harmonic n : ℝ) * x ^ n)
      (2 / Real.sqrt (1 + 4 * x) *
        Real.log ((2 * Real.sqrt (1 + 4 * x)) / (1 + Real.sqrt (1 + 4 * x)))) := by
  have hx' : |-x| < 1 / 4 := by rwa [abs_neg]
  have h := (hasSum_centralBinom_mul_harmonic_mul_pow hx').neg
  have hpos : 0 < 1 + 4 * x := by linarith [abs_lt.mp hx]
  have hrt : 0 < Real.sqrt (1 + 4 * x) := Real.sqrt_pos.mpr hpos
  have hrhs :
      -(2 / Real.sqrt (1 - 4 * -x) *
          Real.log ((1 + Real.sqrt (1 - 4 * -x)) / (2 * Real.sqrt (1 - 4 * -x)))) =
        2 / Real.sqrt (1 + 4 * x) *
          Real.log ((2 * Real.sqrt (1 + 4 * x)) / (1 + Real.sqrt (1 + 4 * x))) := by
    rw [show 1 - 4 * -x = 1 + 4 * x by ring, Real.log_div (by positivity) (by positivity),
      Real.log_div (by positivity) (by positivity)]
    ring
  rw [hrhs] at h
  refine h.congr_fun fun n ↦ ?_
  rw [pow_succ (-1 : ℝ) n, neg_eq_neg_one_mul x, mul_pow]
  ring

end Papers.arxiv_2401_02470
