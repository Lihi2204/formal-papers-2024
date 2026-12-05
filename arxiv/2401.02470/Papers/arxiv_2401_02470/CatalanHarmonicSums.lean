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
public import Papers.arxiv_2401_02470.SpecialGeneratingSeries

import TauCeti.Analysis.SpecialFunctions.Log.NegLogOneSub
import TauCeti.Combinatorics.Enumerative.Catalan

/-!
# Combinatorial Identities with Catalan, Harmonic, and Odd Harmonic Numbers

This module formalizes Section 2 (`Corollaries 2–5` and `Remarks 1–2`) of Adegoke, Frontczak, and
Goy (*Combinatorial sums, series and integrals involving odd harmonic numbers*,
`arXiv:2401.02470v1`), proved entirely under standard Lean axioms:
* `Corollary 2` (`\eqref{cor_id1}`, L234) and `Remark 1` (`L253`, `L258`): convolution identities
  for $4^{n-j} C_j H_{n-j}$ and the extended Catalan shift $C_{-1} = -1/2$;
* `Corollary 3` (`L264`): convolution of central binomial coefficients, Catalan numbers, and odd
  harmonic numbers;
* `Corollary 4` (`L277`) and `Remark 2` (`L290`): quadratic convolution of $\binom{2j}{j} O_j$
  and its Fibonacci–Lucas weighted extension;
* `Corollary 5` (`L296`, `L310`): alternating-sign binomial weighted difference between $O_j$ and
  $H_{n-j}$.

## Main declarations

* `Papers.arxiv_2401_02470.sum_four_pow_mul_catalan_mul_harmonic`,
  `Papers.arxiv_2401_02470.sum_four_pow_mul_catalan_symm`,
  `Papers.arxiv_2401_02470.sum_four_pow_mul_catalanExt_mul_harmonic`
* `Papers.arxiv_2401_02470.sum_centralBinom_mul_catalan_mul_oddHarmonic`
* `Papers.arxiv_2401_02470.sum_centralBinom_mul_oddHarmonic_conv`,
  `Papers.arxiv_2401_02470.sum_centralBinom_mul_oddHarmonic_fib_lucas`
* `Papers.arxiv_2401_02470.sum_Icc_centralBinom_mul_oddHarmonic_sub_harmonic_div`,
  `Papers.arxiv_2401_02470.sum_centralBinom_mul_oddHarmonic_sub_harmonic_div`

## Source correspondence

* Section 2 of `arXiv:2401.02470v1`: `Corollary 2` (`\eqref{cor_id1}`, L231), `Remark 1`
  (`L250–260`), `Corollary 3` (`L261`), `Corollary 4` (`L274`), `Remark 2` (`L288`), and
  `Corollary 5` (`L293`, `L310`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_02470

open Filter Finset Real
open scoped BigOperators Topology

private lemma hasSum_half_sqrt_one_sub_four_mul {x : ℝ} (hx : |x| < 1 / 4) :
    HasSum (fun m : ℕ ↦ (if m = 0 then (1 / 2 : ℝ) else -(catalan (m - 1) : ℝ)) * x ^ m)
      (1 / 2 * Real.sqrt (1 - 4 * x)) := by
  have hcat := (hasSum_catalan_mul_pow_succ hx).neg
  have hshift :
      HasSum (fun m : ℕ ↦ if m = 0 then (0 : ℝ) else -(catalan (m - 1) : ℝ) * x ^ m)
        (-(1 / 2 - 1 / 2 * Real.sqrt (1 - 4 * x))) := by
    refine (hasSum_nat_add_iff' 1).mp ?_
    simp only [sum_range_one, ↓reduceIte, sub_zero]
    refine hcat.congr_fun fun n ↦ ?_
    rw [show n + 1 = 1 + n by omega]
    simp only [Nat.add_sub_cancel_left]
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega))]
    ring
  have h0 : HasSum (fun m : ℕ ↦ if m = 0 then (1 / 2 : ℝ) else 0) (1 / 2) :=
    hasSum_single 0 fun m hm ↦ ite_eq_right hm
  have hadd : HasSum (fun m : ℕ ↦ (if m = 0 then (1 / 2 : ℝ) else -(catalan (m - 1) : ℝ)) * x ^ m)
      (1 / 2 + -(1 / 2 - 1 / 2 * Real.sqrt (1 - 4 * x))) :=
    (h0.add hshift).congr_fun fun m ↦ by rcases m with _ | k <;> simp
  rwa [show (1 / 2 : ℝ) + -(1 / 2 - 1 / 2 * Real.sqrt (1 - 4 * x)) =
      1 / 2 * Real.sqrt (1 - 4 * x) by ring] at hadd

/-- **Corollary 2** (`Section 2`, `\eqref{cor_id1}`, L234):
$\sum_{j=0}^n 4^{n-j} C_j H_{n-j} = 2^{2n+1} H_{n+1} - \binom{2(n+1)}{n+1} O_{n+1}$
for all $n \in \mathbb{N}$. -/
theorem sum_four_pow_mul_catalan_mul_harmonic (n : ℕ) :
    ∑ j ∈ range (n + 1), (4 : ℝ) ^ (n - j) * (catalan j : ℝ) * (harmonic (n - j) : ℝ) =
      (2 : ℝ) ^ (2 * n + 1) * (harmonic (n + 1) : ℝ) -
        (Nat.centralBinom (n + 1) : ℝ) * Harmonic.oddHarmonic (n + 1) 1 := by
  let a : ℕ → ℝ := fun m ↦ if m = 0 then 1 / 2 else -(catalan (m - 1) : ℝ)
  let b : ℕ → ℝ := fun m ↦ (4 : ℝ) ^ m * (harmonic m : ℝ)
  have heq := eq_of_hasSum_pow
    (f := fun x : ℝ ↦ -Real.log (1 - 4 * x) / (2 * Real.sqrt (1 - 4 * x)))
    (by norm_num : (0 : ℝ) < 1 / 4)
    (fun x hx ↦ hasSum_centralBinom_mul_oddHarmonic_mul_pow hx)
    (fun x hx ↦ by
      have hcp := hasSum_pow_cauchy_product (hasSum_half_sqrt_one_sub_four_mul hx)
        (hasSum_four_pow_mul_harmonic_mul_pow hx)
      have hpos : 0 < 1 - 4 * x := by linarith [abs_lt.mp hx]
      have hsq : Real.sqrt (1 - 4 * x) ^ 2 = 1 - 4 * x := Real.sq_sqrt hpos.le
      have hrt : Real.sqrt (1 - 4 * x) ≠ 0 := by positivity
      have h14 : 1 - 4 * x ≠ 0 := hpos.ne'
      have hrhs : 1 / 2 * Real.sqrt (1 - 4 * x) * (-Real.log (1 - 4 * x) / (1 - 4 * x)) =
          -Real.log (1 - 4 * x) / (2 * Real.sqrt (1 - 4 * x)) := by
        field_simp [hrt, h14]
        rw [hsq]
      rwa [hrhs] at hcp)
    (n + 1)
  rw [sum_range_succ'] at heq
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.sub_zero, Nat.succ_sub_succ_eq_sub] at heq
  have hsum_eq :
      ∑ j ∈ range (n + 1), -(catalan j : ℝ) * ((4 : ℝ) ^ (n - j) * (harmonic (n - j) : ℝ)) =
        -(∑ j ∈ range (n + 1), (4 : ℝ) ^ (n - j) * (catalan j : ℝ) * (harmonic (n - j) : ℝ)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq] at heq
  have hpow2 : (1 / 2 : ℝ) * (4 : ℝ) ^ (n + 1) = (2 : ℝ) ^ (2 * n + 1) := by
    rw [show (4 : ℝ) ^ (n + 1) = (2 ^ 2) ^ (n + 1) by norm_num, ← pow_mul,
      show 2 * (n + 1) = (2 * n + 1) + 1 by omega, pow_succ]
    ring
  rw [← mul_assoc, hpow2] at heq
  linarith

/-- **Remark 1** (`Section 2`, L253, reversed-index form of `\eqref{cor_id1}`):
$\sum_{j=0}^n 4^j C_{n-j} H_j = 2^{2n+1} H_{n+1} - (n + 2) C_{n+1} O_{n+1}$
for all $n \in \mathbb{N}$. -/
theorem sum_four_pow_mul_catalan_symm (n : ℕ) :
    ∑ j ∈ range (n + 1), (4 : ℝ) ^ j * (catalan (n - j) : ℝ) * (harmonic j : ℝ) =
      (2 : ℝ) ^ (2 * n + 1) * (harmonic (n + 1) : ℝ) -
        ((n : ℝ) + 2) * (catalan (n + 1) : ℝ) * Harmonic.oddHarmonic (n + 1) 1 := by
  have hrev :
      ∑ j ∈ range (n + 1), (4 : ℝ) ^ j * (catalan (n - j) : ℝ) * (harmonic j : ℝ) =
        ∑ j ∈ range (n + 1), (4 : ℝ) ^ (n - j) * (catalan j : ℝ) * (harmonic (n - j) : ℝ) := by
    refine sum_bij (fun j _ ↦ n - j) (fun j hj ↦ mem_range.mpr (by rw [mem_range] at hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [mem_range] at hj₁ hj₂; omega)
      (fun k hk ↦ ⟨n - k, mem_range.mpr (by rw [mem_range] at hk; omega),
        by rw [mem_range] at hk; omega⟩)
      (fun j hj ↦ by rw [mem_range] at hj; rw [Nat.sub_sub_self (by omega)])
  rw [hrev, sum_four_pow_mul_catalan_mul_harmonic]
  have hcb : ((n + 2 : ℕ) : ℝ) * (catalan (n + 1) : ℝ) = (Nat.centralBinom (n + 1) : ℝ) := by
    have hnat : (n + 2) * catalan (n + 1) = Nat.centralBinom (n + 1) := by
      rw [catalan_eq_centralBinom_div]
      exact Nat.mul_div_cancel' (Nat.succ_dvd_centralBinom (n + 1))
    exact_mod_cast hnat
  push_cast at hcb
  rw [hcb]

/-- **Remark 1** (`Section 2`, L258, extended-Catalan form using $C_{-1} = -1/2$):
$\sum_{j=0}^n 4^j C_{n-j-1} H_{j+1} = -\frac{n + 2}{4} C_{n+1} O_{n+1}$
for all $n \in \mathbb{N}$. -/
theorem sum_four_pow_mul_catalanExt_mul_harmonic (n : ℕ) :
    ∑ j ∈ range (n + 1), (4 : ℝ) ^ j * catalanExt ((n : ℤ) - (j : ℤ) - 1) *
        (harmonic (j + 1) : ℝ) =
      -(((n : ℝ) + 2) / 4) * (catalan (n + 1) : ℝ) * Harmonic.oddHarmonic (n + 1) 1 := by
  rw [sum_range_succ]
  have hlast : (4 : ℝ) ^ n * catalanExt ((n : ℤ) - (n : ℤ) - 1) * (harmonic (n + 1) : ℝ) =
      -(1 / 4 : ℝ) * ((2 : ℝ) ^ (2 * n + 1) * (harmonic (n + 1) : ℝ)) := by
    rw [show (n : ℤ) - (n : ℤ) - 1 = -1 by ring, catalanExt_neg_one,
      show (4 : ℝ) ^ n = (2 ^ 2) ^ n by norm_num, ← pow_mul,
      show (2 : ℝ) ^ (2 * n + 1) = (2 : ℝ) ^ (2 * n) * 2 by rw [pow_succ]]
    ring
  have hhead :
      ∑ j ∈ range n, (4 : ℝ) ^ j * catalanExt ((n : ℤ) - (j : ℤ) - 1) * (harmonic (j + 1) : ℝ) =
        1 / 4 * (∑ j ∈ range (n + 1), (4 : ℝ) ^ j * (catalan (n - j) : ℝ) * (harmonic j : ℝ)) := by
    rw [sum_range_succ', harmonic_zero, Rat.cast_zero, mul_zero, add_zero, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hjn : j < n := mem_range.mp hj
    have hcast : (n : ℤ) - (j : ℤ) - 1 = ((n - (j + 1) : ℕ) : ℤ) := by omega
    rw [hcast, catalanExt_natCast, pow_succ (4 : ℝ) j]
    ring
  rw [hhead, hlast, sum_four_pow_mul_catalan_symm]
  ring

/-- **Corollary 3** (`Section 2`, L264):
$\sum_{j=0}^n \binom{2(n-j)}{n-j} C_j O_{n-j} = \frac{1}{2}\binom{2(n+1)}{n+1} O_{n+1} -
\frac{4^n}{n + 1}$ for all $n \in \mathbb{N}$. -/
theorem sum_centralBinom_mul_catalan_mul_oddHarmonic (n : ℕ) :
    ∑ j ∈ range (n + 1), (Nat.centralBinom (n - j) : ℝ) * (catalan j : ℝ) *
        Harmonic.oddHarmonic (n - j) 1 =
      1 / 2 * (Nat.centralBinom (n + 1) : ℝ) * Harmonic.oddHarmonic (n + 1) 1 -
        (4 : ℝ) ^ n / ((n : ℝ) + 1) := by
  let a : ℕ → ℝ := fun m ↦ if m = 0 then 1 / 2 else -(catalan (m - 1) : ℝ)
  let b : ℕ → ℝ := fun m ↦ (Nat.centralBinom m : ℝ) * Harmonic.oddHarmonic m 1
  let c : ℕ → ℝ := fun m ↦ (4 : ℝ) ^ m / (m : ℝ) / 4
  have hlog : ∀ {x : ℝ}, |x| < 1 / 4 →
      HasSum (fun m : ℕ ↦ ((4 : ℝ) ^ m / (m : ℝ)) * x ^ m) (-Real.log (1 - 4 * x)) := by
    intro x hx
    have h4x : |4 * x| < 1 := by rw [abs_mul, abs_of_pos (by norm_num)]; linarith
    refine (Real.hasSum_pow_div_natCast h4x).congr_fun fun m ↦ ?_
    rw [mul_pow]; ring
  have heq := eq_of_hasSum_pow
    (a := c) (b := fun m ↦ ∑ j ∈ range (m + 1), a j * b (m - j))
    (f := fun x : ℝ ↦ -Real.log (1 - 4 * x) / 4)
    (by norm_num : (0 : ℝ) < 1 / 4)
    (fun x hx ↦ ((hlog hx).div_const 4).congr_fun fun m ↦ by dsimp [c]; ring)
    (fun x hx ↦ by
      have hcp := hasSum_pow_cauchy_product (hasSum_half_sqrt_one_sub_four_mul hx)
        (hasSum_centralBinom_mul_oddHarmonic_mul_pow hx)
      have hrhs : 1 / 2 * Real.sqrt (1 - 4 * x) *
            (-Real.log (1 - 4 * x) / (2 * Real.sqrt (1 - 4 * x))) =
          -Real.log (1 - 4 * x) / 4 := by
        have hpos : 0 < 1 - 4 * x := by linarith [abs_lt.mp hx]
        have hrt : Real.sqrt (1 - 4 * x) ≠ 0 := by positivity
        field_simp [hrt]
        ring
      rwa [hrhs] at hcp)
    (n + 1)
  dsimp only [a, b, c] at heq
  rw [sum_range_succ'] at heq
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
    Nat.sub_zero, Nat.succ_sub_succ_eq_sub] at heq
  have hsum_eq :
      ∑ j ∈ range (n + 1), -(catalan j : ℝ) *
          ((Nat.centralBinom (n - j) : ℝ) * Harmonic.oddHarmonic (n - j) 1) =
        -(∑ j ∈ range (n + 1), (Nat.centralBinom (n - j) : ℝ) * (catalan j : ℝ) *
          Harmonic.oddHarmonic (n - j) 1) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq] at heq
  have hpow4 : (4 : ℝ) ^ (n + 1) / ((n + 1 : ℕ) : ℝ) / 4 = (4 : ℝ) ^ n / ((n : ℝ) + 1) := by
    rw [pow_succ]; push_cast
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn1]
  linarith

/-- **Corollary 4** (`Section 2`, L277):
$\sum_{j=0}^n \binom{2j}{j}\binom{2(n-j)}{n-j} O_j O_{n-j} =
4^{n-1} \sum_{j=1}^n \frac{H_{n-j}}{j}$ for all $n \in \mathbb{N}$. -/
theorem sum_centralBinom_mul_oddHarmonic_conv (n : ℕ) :
    ∑ j ∈ range (n + 1), (Nat.centralBinom j : ℝ) * (Nat.centralBinom (n - j) : ℝ) *
        Harmonic.oddHarmonic j 1 * Harmonic.oddHarmonic (n - j) 1 =
      (4 : ℝ) ^ ((n : ℤ) - 1) * ∑ j ∈ Icc 1 n, (harmonic (n - j) : ℝ) / (j : ℝ) := by
  let a : ℕ → ℝ := fun m ↦ (Nat.centralBinom m : ℝ) * Harmonic.oddHarmonic m 1
  let b : ℕ → ℝ := fun m ↦ (4 : ℝ) ^ m * (∑ j ∈ Icc 1 m, (harmonic (m - j) : ℝ) / (j : ℝ)) / 4
  have heq := eq_of_hasSum_pow
    (a := fun m ↦ ∑ j ∈ range (m + 1), a j * a (m - j)) (b := b)
    (f := fun x : ℝ ↦ Real.log (1 - 4 * x) ^ 2 / (1 - 4 * x) / 4)
    (by norm_num : (0 : ℝ) < 1 / 4)
    (fun x hx ↦ by
      have hcp := hasSum_pow_cauchy_product
        (hasSum_centralBinom_mul_oddHarmonic_mul_pow hx)
        (hasSum_centralBinom_mul_oddHarmonic_mul_pow hx)
      have hpos : 0 < 1 - 4 * x := by linarith [abs_lt.mp hx]
      have hsq : Real.sqrt (1 - 4 * x) ^ 2 = 1 - 4 * x := Real.sq_sqrt hpos.le
      have hrt : Real.sqrt (1 - 4 * x) ≠ 0 := by positivity
      have h14 : 1 - 4 * x ≠ 0 := hpos.ne'
      have hrhs : (-Real.log (1 - 4 * x) / (2 * Real.sqrt (1 - 4 * x))) *
            (-Real.log (1 - 4 * x) / (2 * Real.sqrt (1 - 4 * x))) =
          Real.log (1 - 4 * x) ^ 2 / (1 - 4 * x) / 4 := by
        field_simp [hrt, h14]
        rw [hsq]
        ring
      rwa [hrhs] at hcp)
    (fun x hx ↦ ((hasSum_sum_harmonic_div_mul_pow hx).div_const 4).congr_fun fun m ↦ by
      dsimp [b]; ring)
    n
  dsimp only [b] at heq
  rw [div_eq_mul_inv, mul_comm _ (4 : ℝ)⁻¹, ← mul_assoc,
    show (4 : ℝ)⁻¹ * (4 : ℝ) ^ n = (4 : ℝ) ^ ((n : ℤ) - 1) by
      rw [zpow_sub₀ (by norm_num), zpow_one, zpow_natCast]; ring] at heq
  rw [← heq]
  refine sum_congr rfl fun j _ ↦ ?_
  dsimp [a]; ring

/-- **Remark 2** (`Section 2`, L290):
$\sum_{j=0}^n \binom{2j}{j}\binom{2(n-j)}{n-j} O_j O_{n-j} F_{rj} L_{r(n-j)} =
4^{n-1} F_{rn} \sum_{j=1}^n \frac{H_{n-j}}{j}$ for all $n \in \mathbb{N}$ and $r \in \mathbb{Z}$. -/
theorem sum_centralBinom_mul_oddHarmonic_fib_lucas (n : ℕ) (r : ℤ) :
    ∑ j ∈ range (n + 1), (Nat.centralBinom j : ℝ) * (Nat.centralBinom (n - j) : ℝ) *
        Harmonic.oddHarmonic j 1 * Harmonic.oddHarmonic (n - j) 1 *
        (Int.fib (r * j) : ℝ) * (Int.lucas (r * (n - j)) : ℝ) =
      (4 : ℝ) ^ ((n : ℤ) - 1) * (Int.fib (r * n) : ℝ) *
        ∑ j ∈ Icc 1 n, (harmonic (n - j) : ℝ) / (j : ℝ) := by
  set S : ℝ := ∑ j ∈ range (n + 1), (Nat.centralBinom j : ℝ) * (Nat.centralBinom (n - j) : ℝ) *
      Harmonic.oddHarmonic j 1 * Harmonic.oddHarmonic (n - j) 1 *
      (Int.fib (r * j) : ℝ) * (Int.lucas (r * (n - j)) : ℝ)
  have hrev :
      S = ∑ j ∈ range (n + 1), (Nat.centralBinom j : ℝ) * (Nat.centralBinom (n - j) : ℝ) *
        Harmonic.oddHarmonic j 1 * Harmonic.oddHarmonic (n - j) 1 *
        (Int.fib (r * (n - j)) : ℝ) * (Int.lucas (r * j) : ℝ) := by
    dsimp [S]
    refine sum_bij (fun j _ ↦ n - j) (fun j hj ↦ mem_range.mpr (by rw [mem_range] at hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by rw [mem_range] at hj₁ hj₂; omega)
      (fun k hk ↦ ⟨n - k, mem_range.mpr (by rw [mem_range] at hk; omega),
        by rw [mem_range] at hk; omega⟩)
      (fun j hj ↦ ?_)
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have hsub : ((n - j : ℕ) : ℤ) = (n : ℤ) - (j : ℤ) := Int.ofNat_sub hjn
    rw [Nat.sub_sub_self hjn, hsub, show (n : ℤ) - ((n : ℤ) - (j : ℤ)) = (j : ℤ) by ring]
    ring
  have htwo : 2 * S = 2 * ((4 : ℝ) ^ ((n : ℤ) - 1) * (Int.fib (r * n) : ℝ) *
      ∑ j ∈ Icc 1 n, (harmonic (n - j) : ℝ) / (j : ℝ)) := by
    calc 2 * S = S + S := two_mul S
      _ = S + ∑ j ∈ range (n + 1), (Nat.centralBinom j : ℝ) * (Nat.centralBinom (n - j) : ℝ) *
            Harmonic.oddHarmonic j 1 * Harmonic.oddHarmonic (n - j) 1 *
            (Int.fib (r * (n - j)) : ℝ) * (Int.lucas (r * j) : ℝ) := by
          nth_rw 2 [hrev]
      _ = ∑ j ∈ range (n + 1), (Nat.centralBinom j : ℝ) * (Nat.centralBinom (n - j) : ℝ) *
            Harmonic.oddHarmonic j 1 * Harmonic.oddHarmonic (n - j) 1 *
            ((Int.fib (r * j) : ℝ) * (Int.lucas (r * (n - j)) : ℝ) +
              (Int.fib (r * (n - j)) : ℝ) * (Int.lucas (r * j) : ℝ)) := by
          rw [← sum_add_distrib]
          refine sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j ∈ range (n + 1), (Nat.centralBinom j : ℝ) * (Nat.centralBinom (n - j) : ℝ) *
            Harmonic.oddHarmonic j 1 * Harmonic.oddHarmonic (n - j) 1 *
            (2 * (Int.fib (r * n) : ℝ)) := by
          refine sum_congr rfl fun j _ ↦ ?_
          have hfl := Int.two_mul_fib_add (r * (j : ℤ)) (r * ((n : ℤ) - (j : ℤ)))
          rw [show r * (j : ℤ) + r * ((n : ℤ) - (j : ℤ)) = r * (n : ℤ) by ring] at hfl
          have hflR : (Int.fib (r * j) : ℝ) * (Int.lucas (r * (n - j)) : ℝ) +
              (Int.fib (r * (n - j)) : ℝ) * (Int.lucas (r * j) : ℝ) =
              2 * (Int.fib (r * n) : ℝ) := by
            exact_mod_cast (by linarith [hfl] : Int.fib (r * j) * Int.lucas (r * (n - j)) +
              Int.fib (r * (n - j)) * Int.lucas (r * j) = 2 * Int.fib (r * n))
          rw [hflR]
      _ = 2 * ((Int.fib (r * n) : ℝ) *
            ∑ j ∈ range (n + 1), (Nat.centralBinom j : ℝ) * (Nat.centralBinom (n - j) : ℝ) *
              Harmonic.oddHarmonic j 1 * Harmonic.oddHarmonic (n - j) 1) := by
          rw [mul_sum, mul_sum]
          refine sum_congr rfl fun j _ ↦ by ring
      _ = 2 * ((4 : ℝ) ^ ((n : ℤ) - 1) * (Int.fib (r * n) : ℝ) *
            ∑ j ∈ Icc 1 n, (harmonic (n - j) : ℝ) / (j : ℝ)) := by
          rw [sum_centralBinom_mul_oddHarmonic_conv]; ring
  linarith

/-- **Corollary 5** (`Section 2`, L296):
$\sum_{j=0}^n \binom{2j}{j} \frac{O_j - H_{n-j}}{4^j (n + 1 - j)} = 0$
for all $n \in \mathbb{N}$. -/
theorem sum_centralBinom_mul_oddHarmonic_sub_harmonic_div (n : ℕ) :
    ∑ j ∈ range (n + 1), (Nat.centralBinom j : ℝ) *
        (Harmonic.oddHarmonic j 1 - (harmonic (n - j) : ℝ)) /
          ((4 : ℝ) ^ j * ((n : ℝ) + 1 - (j : ℝ))) = 0 := by
  let a : ℕ → ℝ := fun m ↦ (Nat.centralBinom m : ℝ) / (4 : ℝ) ^ m
  let b : ℕ → ℝ := fun m ↦ if m = 0 then 0 else (harmonic (m - 1) : ℝ) / (m : ℝ)
  let c : ℕ → ℝ := fun m ↦ (Nat.centralBinom m : ℝ) * Harmonic.oddHarmonic m 1 / (4 : ℝ) ^ m
  let d : ℕ → ℝ := fun m ↦ if m = 0 then 0 else 1 / (m : ℝ)
  have heq := eq_of_hasSum_pow
    (f := fun x : ℝ ↦ Real.log (1 - x) ^ 2 / (2 * Real.sqrt (1 - x)))
    (by norm_num : (0 : ℝ) < 1)
    (fun x hx ↦ by
      have hx4 : |x / 4| < 1 / 4 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
      have hcb : HasSum (fun m : ℕ ↦ a m * x ^ m) (1 / Real.sqrt (1 - x)) := by
        have h := hasSum_centralBinom_mul_pow hx4
        rw [show 1 - 4 * (x / 4) = 1 - x by ring] at h
        refine h.congr_fun fun m ↦ ?_
        dsimp [a]; rw [div_pow]; ring
      have hlog2 : HasSum (fun m : ℕ ↦ b m * x ^ m) (1 / 2 * Real.log (1 - x) ^ 2) := by
        refine (hasSum_harmonic_sub_one_div_mul_pow hx).congr_fun fun m ↦ ?_
        rcases m with _ | k <;> simp [b]
      have hcp := hasSum_pow_cauchy_product hcb hlog2
      have hrhs : 1 / Real.sqrt (1 - x) * (1 / 2 * Real.log (1 - x) ^ 2) =
          Real.log (1 - x) ^ 2 / (2 * Real.sqrt (1 - x)) := by ring
      rwa [hrhs] at hcp)
    (fun x hx ↦ by
      have hx4 : |x / 4| < 1 / 4 := by
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]; linarith
      have hodd : HasSum (fun m : ℕ ↦ c m * x ^ m)
          (-Real.log (1 - x) / (2 * Real.sqrt (1 - x))) := by
        have h := hasSum_centralBinom_mul_oddHarmonic_mul_pow hx4
        rw [show 1 - 4 * (x / 4) = 1 - x by ring] at h
        refine h.congr_fun fun m ↦ ?_
        dsimp [c]; rw [div_pow]; ring
      have hlog : HasSum (fun m : ℕ ↦ d m * x ^ m) (-Real.log (1 - x)) := by
        refine (Real.hasSum_pow_div_natCast hx).congr_fun fun m ↦ ?_
        rcases m with _ | k
        · simp [d]
        · simp [d, div_eq_mul_inv, mul_comm]
      have hcp := hasSum_pow_cauchy_product hodd hlog
      have hrhs : (-Real.log (1 - x) / (2 * Real.sqrt (1 - x))) * (-Real.log (1 - x)) =
          Real.log (1 - x) ^ 2 / (2 * Real.sqrt (1 - x)) := by ring
      rwa [hrhs] at hcp)
    (n + 1)
  conv_lhs at heq => rw [sum_range_succ]
  conv_rhs at heq => rw [sum_range_succ]
  simp only [a, b, c, d, Nat.sub_self, ↓reduceIte, mul_zero, add_zero] at heq
  have hsum :
      ∑ j ∈ range (n + 1), (Nat.centralBinom j : ℝ) / (4 : ℝ) ^ j *
          b (n + 1 - j) =
        ∑ j ∈ range (n + 1), (Nat.centralBinom j : ℝ) * Harmonic.oddHarmonic j 1 / (4 : ℝ) ^ j *
          d (n + 1 - j) := heq
  have hsub :
      ∑ j ∈ range (n + 1), ((Nat.centralBinom j : ℝ) * Harmonic.oddHarmonic j 1 / (4 : ℝ) ^ j *
          d (n + 1 - j) - (Nat.centralBinom j : ℝ) / (4 : ℝ) ^ j * b (n + 1 - j)) = 0 := by
    rw [sum_sub_distrib, hsum, sub_self]
  rw [← hsub]
  refine sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hj)
  have hne : n + 1 - j ≠ 0 := by omega
  dsimp [b, d]
  simp only [hne, ↓reduceIte]
  rw [show n + 1 - j - 1 = n - j by omega,
    show ((n + 1 - j : ℕ) : ℝ) = (n : ℝ) + 1 - (j : ℝ) by
      rw [Nat.cast_sub (by omega)]; push_cast; ring]
  have hne' : (n : ℝ) + 1 - (j : ℝ) ≠ 0 := by
    have : (j : ℝ) ≤ n := by exact_mod_cast hjn
    linarith
  have h4j : (4 : ℝ) ^ j ≠ 0 := by positivity
  field_simp [hne', h4j]

/-- **Corollary 5**, separated $j = 0$ form (`Section 2`, L310):
$\sum_{j=1}^n \binom{2j}{j} \frac{O_j - H_{n-j}}{4^j (n + 1 - j)} = \frac{H_n}{n + 1}$
for all $n \in \mathbb{N}$. -/
theorem sum_Icc_centralBinom_mul_oddHarmonic_sub_harmonic_div (n : ℕ) :
    ∑ j ∈ Icc 1 n, (Nat.centralBinom j : ℝ) *
        (Harmonic.oddHarmonic j 1 - (harmonic (n - j) : ℝ)) /
          ((4 : ℝ) ^ j * ((n : ℝ) + 1 - (j : ℝ))) =
      (harmonic n : ℝ) / ((n : ℝ) + 1) := by
  have h0 := sum_centralBinom_mul_oddHarmonic_sub_harmonic_div n
  rw [sum_range_succ'] at h0
  simp only [Nat.centralBinom_zero, Nat.cast_one, Harmonic.oddHarmonic_zero_left, zero_sub,
    Nat.sub_zero, pow_zero, Nat.cast_zero, sub_zero, one_mul] at h0
  have hbij :
      ∑ k ∈ range n, (Nat.centralBinom (k + 1) : ℝ) *
          (Harmonic.oddHarmonic (k + 1) 1 - (harmonic (n - (k + 1)) : ℝ)) /
            ((4 : ℝ) ^ (k + 1) * ((n : ℝ) + 1 - ((k + 1 : ℕ) : ℝ))) =
        ∑ j ∈ Icc 1 n, (Nat.centralBinom j : ℝ) *
          (Harmonic.oddHarmonic j 1 - (harmonic (n - j) : ℝ)) /
            ((4 : ℝ) ^ j * ((n : ℝ) + 1 - (j : ℝ))) := by
    refine sum_bij (fun k _ ↦ k + 1)
      (fun k hk ↦ mem_Icc.mpr ⟨by omega, Nat.succ_le_of_lt (mem_range.mp hk)⟩)
      (fun k₁ _ k₂ _ h ↦ by omega)
      (fun j hj ↦ ⟨j - 1, mem_range.mpr (by rw [mem_Icc] at hj; omega),
        by rw [mem_Icc] at hj; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, neg_div] at h0
  linarith

end Papers.arxiv_2401_02470
