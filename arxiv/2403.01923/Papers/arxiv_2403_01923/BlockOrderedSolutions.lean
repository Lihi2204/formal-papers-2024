module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. G. Karthick Babu, Ranjan Bera, B. Sury,
   "Linear Congruences and a Conjecture of Bibak", arXiv:2403.01923,
   https://arxiv.org/abs/2403.01923. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_01923.BlockOrderedGenFun
public import Papers.arxiv_2403_01923.GaussRamanujan

import Mathlib.Data.Nat.Choose.Basic

/-!
# Block-Ordered Solutions of Linear Congruences (Theorem 3)

This module formalizes the blockwise non-increasing linear congruence counting theorem
(`blockOrderedSolutionCount`), working under standard Lean axioms:

1. Uses `sum_antitone_expChar_eq_coeff_powerSeries` from `BlockOrderedGenFun` (and
   `sum_blockOrderedSolutionCount_const_dft_eq_coeff_multiBlock` via `MultiBlockPartitions`) to
   evaluate the blockwise Fourier coefficients.
2. Proves the repaired Part 1 formula (`blockOrderedSolutionCount_eq_sum_divisors`) with the
   explicit $(n / d_i) \mid k_i$ divisibility filter and the repaired Part 2 formula
   (`blockOrderedSolutionCount_eq_zero_of_not_dvd_gcd` and
   `blockOrderedSolutionCount_of_common_gcd`) with the $f \mid b$ guard and
   `ZMod.intRamanujanSum d (b / f)`.
3. Supplies concrete counterexamples to the omitted Part 1 filter, the unguarded Part 2 claim at
   $b = 1$, and the unedited $C_d(b)$ factor at $b = 2$; proves Bibak's $t = 1, a = 1$ formula and
   the $k_i = 1$ reduction to Lehmer's theorem; and verifies the paper's modulo $6$ ($63$) and
   modulo $4$ ($24$) illustrations.

## Main declarations

* `Papers.«arxiv-2403.01923».sum_Icc_filter_gcd_expChar`: Ramanujan sum evaluation of filtered
  exponential sums over $\{1, \dots, n\}$ on `ZMod.intRamanujanSum`.
* `Papers.«arxiv-2403.01923».blockOrderedSolutionCount_eq_sum_divisors`: repaired Part 1 of the
  block-ordered linear congruence theorem.
* `Papers.«arxiv-2403.01923».blockOrderedSolutionCount_eq_zero_of_not_dvd_gcd`,
  `Papers.«arxiv-2403.01923».blockOrderedSolutionCount_of_common_gcd`: repaired Part 2 when
  $\gcd(a_i, n) = f$ for all $i$.
* `Papers.«arxiv-2403.01923».counterexample_perm_thm_part1_missing_filter`,
  `Papers.«arxiv-2403.01923».counterexample_perm_thm_part2_not_dvd`,
  `Papers.«arxiv-2403.01923».counterexample_perm_thm_part2_unedited_ramanujan`: errata witnesses.
* `Papers.«arxiv-2403.01923».blockOrderedSolutionCount_single_one`,
  `Papers.«arxiv-2403.01923».blockOrderedSolutionCount_ones_eq_linearCongruenceCount`,
  `Papers.«arxiv-2403.01923».blockOrderedSolutionCount_benchmark_mod_six`,
  `Papers.«arxiv-2403.01923».blockOrderedSolutionCount_benchmark_mod_four`: specializations and
  numerical illustrations.
-/

public section

namespace Papers.arxiv_2403_01923

open Finset

/-! ### Ramanujan Grouping Lemma and Theorem 3 (`perm thm`) -/

/-- For $n > 0$, $f \mid n$ with $f > 0$, $(f : \mathbb{Z}) \mid b$, and $g \mid (n / f)$,
$$\sum_{\substack{m = 1 \\ \gcd(m, n / f) = g}}^n e\left(\frac{-bm}{n}\right)
  = f \cdot C_{(n / f) / g}(b / f).$$ -/
theorem sum_Icc_filter_gcd_expChar {n f g : ℕ} (hn : 0 < n) (hf_pos : 0 < f) (hf : f ∣ n)
    (hg : g ∣ n / f) {b : ℤ} (hb : (f : ℤ) ∣ b) :
    ∑ m ∈ (Finset.Icc (1 : ℤ) n).filter (fun m ↦ Int.gcd m ((n / f : ℕ) : ℤ) = g),
        expChar (-(b * m : ℝ) / n) =
      (f : ℂ) * (ZMod.intRamanujanSum ((n / f) / g) (b / f) : ℂ) := by
  set q₀ := n / f
  have hfq₀ : f * q₀ = n := Nat.mul_div_cancel' hf
  have hq₀_pos : 0 < q₀ := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hfq₀ ▸ hn.ne'))
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg hq₀_pos
  set d := q₀ / g
  have hgd : g * d = q₀ := Nat.mul_div_cancel' hg
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hgd ▸ hq₀_pos.ne'))
  obtain ⟨b', rfl⟩ := hb
  have hbf : ((f : ℤ) * b') / (f : ℤ) = b' := Int.mul_ediv_cancel_left b' (by positivity)
  rw [hbf]
  have hbij :
      (∑ m ∈ (Finset.Icc (1 : ℤ) n).filter (fun m ↦ Int.gcd m (q₀ : ℤ) = g),
        expChar (-(((f : ℤ) * b' : ℤ) * m : ℝ) / n)) =
      ∑ p ∈ Finset.range f ×ˢ (Finset.Icc (1 : ℕ) d).filter (Nat.Coprime · d),
        expChar (-(b' * (p.2 : ℝ) : ℝ) / d) := by
    refine Finset.sum_nbij'
      (fun m ↦ (((m / (g : ℤ) - 1) / (d : ℤ)).toNat,
        ((m / (g : ℤ) - 1) % (d : ℤ) + 1).toNat))
      (fun p ↦ (g : ℤ) * ((p.1 : ℤ) * (d : ℤ) + (p.2 : ℤ))) ?_ ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨hm1, hmn⟩, hmg⟩ := hm
      have hgm : (g : ℤ) ∣ m := hmg ▸ Int.gcd_dvd_left m q₀
      set u := m / (g : ℤ)
      have hu_eq : (g : ℤ) * u = m := Int.mul_ediv_cancel' hgm
      have hu_pos : 1 ≤ u := by nlinarith
      have hu_le : u ≤ (f : ℤ) * (d : ℤ) := by
        have hgn : (g : ℤ) * ((f : ℤ) * (d : ℤ)) = (n : ℤ) := by
          exact_mod_cast (by calc g * (f * d) = f * (g * d) := by ring
            _ = f * q₀ := by rw [hgd]
            _ = n := hfq₀)
        nlinarith
      have hq_nn : 0 ≤ (u - 1) / (d : ℤ) := Int.ediv_nonneg (by omega) (by positivity)
      have hq_lt : (u - 1) / (d : ℤ) < f := by
        rw [Int.ediv_lt_iff_lt_mul (by positivity)]
        omega
      have hr_nn : 0 ≤ (u - 1) % (d : ℤ) := Int.emod_nonneg _ (by positivity)
      have hr_lt : (u - 1) % (d : ℤ) < d := Int.emod_lt_of_pos _ (by positivity)
      have hcop_u : Nat.Coprime u.natAbs d := by
        have hgcd_u : g * Int.gcd u d = g := by
          have hgm2 := Int.gcd_mul_left (g : ℤ) u (d : ℤ)
          rw [Int.natAbs_natCast] at hgm2
          calc g * Int.gcd u d = Int.gcd ((g : ℤ) * u) ((g : ℤ) * (d : ℤ)) := hgm2.symm
            _ = g := by rw [hu_eq, show (g : ℤ) * (d : ℤ) = (q₀ : ℤ) by exact_mod_cast hgd, hmg]
        exact Nat.eq_of_mul_eq_mul_left hg_pos (hgcd_u.trans (mul_one g).symm)
      set r := ((u - 1) % (d : ℤ) + 1).toNat
      have hr_eq : (r : ℤ) = (u - 1) % (d : ℤ) + 1 := Int.toNat_of_nonneg (by omega)
      have hcop_r : r.Coprime d := by
        have h1 : Nat.gcd r d = Int.gcd (r : ℤ) d := by simp
        have h2 : Int.gcd (r : ℤ) d = Int.gcd u d := by
          refine Nat.dvd_antisymm ?_ ?_
          · have hr_dvd : (Int.gcd (r : ℤ) d : ℤ) ∣ u := by
              have hdm := Int.emod_add_mul_ediv (u - 1) d
              have hdiv_r : (Int.gcd (r : ℤ) d : ℤ) ∣ (r : ℤ) := Int.gcd_dvd_left _ _
              have hdiv_d : (Int.gcd (r : ℤ) d : ℤ) ∣ (d : ℤ) := Int.gcd_dvd_right _ _
              have : u = (r : ℤ) + (d : ℤ) * ((u - 1) / (d : ℤ)) := by linarith
              rw [this]
              exact dvd_add hdiv_r (dvd_mul_of_dvd_left hdiv_d _)
            exact Int.dvd_gcd hr_dvd (Int.gcd_dvd_right _ _)
          · have hu_dvd : (Int.gcd u d : ℤ) ∣ (r : ℤ) := by
              have hdm := Int.emod_add_mul_ediv (u - 1) d
              have hdiv_u : (Int.gcd u d : ℤ) ∣ u := Int.gcd_dvd_left _ _
              have hdiv_d : (Int.gcd u d : ℤ) ∣ (d : ℤ) := Int.gcd_dvd_right _ _
              have : (r : ℤ) = u - (d : ℤ) * ((u - 1) / (d : ℤ)) := by linarith
              rw [this]
              exact dvd_sub hdiv_u (dvd_mul_of_dvd_left hdiv_d _)
            exact Int.dvd_gcd hu_dvd (Int.gcd_dvd_right _ _)
        rw [Nat.Coprime, h1, h2]
        simpa [Int.gcd] using hcop_u
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
      refine ⟨by omega, ⟨by omega, by omega⟩, hcop_r⟩
    · intro p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hp
      obtain ⟨hp1, ⟨hp2_1, hp2_2⟩, hcop⟩ := hp
      rw [Finset.mem_filter, Finset.mem_Icc]
      have hle_n : (g : ℤ) * ((p.1 : ℤ) * (d : ℤ) + (p.2 : ℤ)) ≤ (n : ℤ) := by
        have hgn : (g : ℤ) * ((f : ℤ) * (d : ℤ)) = (n : ℤ) := by
          exact_mod_cast (by calc g * (f * d) = f * (g * d) := by ring
            _ = f * q₀ := by rw [hgd]
            _ = n := hfq₀)
        have h1 : (p.1 : ℤ) * (d : ℤ) + (p.2 : ℤ) ≤ (f : ℤ) * (d : ℤ) := by
          have hp1' : (p.1 : ℤ) + 1 ≤ (f : ℤ) := by omega
          nlinarith
        nlinarith
      have hgcd : Int.gcd ((g : ℤ) * ((p.1 : ℤ) * (d : ℤ) + (p.2 : ℤ))) q₀ = g := by
        have hgm2 := Int.gcd_mul_left (g : ℤ) ((p.1 : ℤ) * (d : ℤ) + (p.2 : ℤ)) (d : ℤ)
        rw [Int.natAbs_natCast, show (g : ℤ) * (d : ℤ) = (q₀ : ℤ) by exact_mod_cast hgd] at hgm2
        have hcop_z : Int.gcd ((p.1 : ℤ) * (d : ℤ) + (p.2 : ℤ)) d = 1 := by
          rw [add_comm ((p.1 : ℤ) * (d : ℤ)), Int.gcd_add_mul_right_left]
          simpa using hcop.gcd_eq_one
        rw [hgm2, hcop_z, mul_one]
      exact ⟨⟨by nlinarith, hle_n⟩, hgcd⟩
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      have hgm : (g : ℤ) ∣ m := hm.2 ▸ Int.gcd_dvd_left m q₀
      set u := m / (g : ℤ)
      have hu_eq : (g : ℤ) * u = m := Int.mul_ediv_cancel' hgm
      have hu_pos : 1 ≤ u := by nlinarith
      have hq_nn : 0 ≤ (u - 1) / (d : ℤ) := Int.ediv_nonneg (by omega) (by positivity)
      have hr_nn : 0 ≤ (u - 1) % (d : ℤ) := Int.emod_nonneg _ (by positivity)
      rw [Int.toNat_of_nonneg hq_nn, Int.toNat_of_nonneg (by omega)]
      have hdm := Int.emod_add_mul_ediv (u - 1) d
      calc (g : ℤ) * (((u - 1) / (d : ℤ)) * (d : ℤ) + ((u - 1) % (d : ℤ) + 1))
          = (g : ℤ) * u := by congr 1; linarith
        _ = m := hu_eq
    · intro p hp
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hp
      obtain ⟨_, ⟨_, _⟩, _⟩ := hp
      ext
      · dsimp only
        rw [Int.mul_ediv_cancel_left _ (by positivity),
          show ((p.1 : ℤ) * (d : ℤ) + (p.2 : ℤ) - 1) =
            (p.2 - 1 : ℤ) + (d : ℤ) * (p.1 : ℤ) by ring,
          Int.add_mul_ediv_left _ _ (by positivity),
          Int.ediv_eq_zero_of_lt (by omega) (by omega), zero_add,
          Int.toNat_natCast]
      · dsimp only
        rw [Int.mul_ediv_cancel_left _ (by positivity),
          show ((p.1 : ℤ) * (d : ℤ) + (p.2 : ℤ) - 1) =
            (p.2 - 1 : ℤ) + (d : ℤ) * (p.1 : ℤ) by ring,
          Int.add_mul_emod_self_left,
          Int.emod_eq_of_lt (by omega) (by omega)]
        omega
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_Icc] at hm
      have hgm : (g : ℤ) ∣ m := hm.2 ▸ Int.gcd_dvd_left m q₀
      set u := m / (g : ℤ)
      have hu_eq : (g : ℤ) * u = m := Int.mul_ediv_cancel' hgm
      have hu_pos : 1 ≤ u := by nlinarith
      have hr_nn : 0 ≤ (u - 1) % (d : ℤ) := Int.emod_nonneg _ (by positivity)
      set r := ((u - 1) % (d : ℤ) + 1).toNat
      have hr_eq : (r : ℤ) = (u - 1) % (d : ℤ) + 1 := Int.toNat_of_nonneg (by omega)
      have hdiff_int : ∃ k : ℤ,
          (-(((f : ℤ) * b' : ℤ) * m : ℝ) / n) - (-(b' * (r : ℝ) : ℝ) / d) = (k : ℝ) := by
        have hdvd_k : (d : ℤ) ∣ u - (r : ℤ) := by
          have hdm := Int.emod_add_mul_ediv (u - 1) d
          exact ⟨(u - 1) / (d : ℤ), by linarith⟩
        obtain ⟨k, hk⟩ := hdvd_k
        refine ⟨-b' * k, ?_⟩
        have hn_eq : (n : ℝ) = (f : ℝ) * (g : ℝ) * (d : ℝ) := by
          exact_mod_cast (by calc n = f * q₀ := hfq₀.symm
            _ = f * (g * d) := by rw [hgd]
            _ = f * g * d := by ring)
        have hm_eq : (m : ℝ) = (g : ℝ) * (u : ℝ) := by exact_mod_cast hu_eq.symm
        have hk_r : (u : ℝ) - (r : ℝ) = (d : ℝ) * (k : ℝ) := by exact_mod_cast hk
        have hf0 : (f : ℝ) ≠ 0 := by positivity
        have hg0 : (g : ℝ) ≠ 0 := by positivity
        have hd0 : (d : ℝ) ≠ 0 := by positivity
        push_cast
        rw [hn_eq, hm_eq]
        field_simp
        linear_combination -(b' : ℝ) * hk_r
      obtain ⟨k, hk⟩ := hdiff_int
      have harg : (-(((f : ℤ) * b' : ℤ) * m : ℝ) / n) =
          -(b' * (r : ℝ) : ℝ) / d + (k : ℝ) := by
        linarith
      rw [harg, expChar_add, expChar_intCast, mul_one]
  rw [hbij, Finset.sum_product]
  dsimp only
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  congr 1
  rw [← ZMod.intRamanujanSum_neg_right d b', ← sum_Icc_isCoprime_expChar_eq_intRamanujanSum]
  push_cast
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  congr 2
  ring

private lemma isPeriodicArith_blockOrderedSolutionCount {n t : ℕ} (hn : 0 < n) (ks : Fin t → ℕ)
    (as : Fin t → ℤ) :
    IsPeriodicArith n (fun b ↦ (blockOrderedSolutionCount n ks as b : ℂ)) := fun b ↦ by
  have : NeZero n := ⟨hn.ne'⟩
  simp only [blockOrderedSolutionCount_eq_card, Int.cast_add, Int.cast_natCast, ZMod.natCast_self,
    add_zero]

/-- **Blockwise order-restricted linear congruence formula (general case, repaired)**: for
$n > 0$, $k_1, \dots, k_t \in \mathbb{N}$, $a_1, \dots, a_t \in \mathbb{Z}$, and $b \in \mathbb{Z}$,
the number of blockwise non-increasing solutions to
$\sum_{i=1}^t a_i \sum_{j=1}^{k_i} x_{i, j} \equiv b \pmod n$ is
$$M_n(k_1, \dots, k_t, a_1, \dots, a_t, b) = \frac{1}{n}
\sum_{\substack{d_1, \dots, d_t \mid n \\ (n / d_i) \mid k_i}}
\prod_{i=1}^t \frac{d_i}{d_i + k_i d_i / n} \binom{d_i + k_i d_i / n}{k_i d_i / n}
\sum_{\substack{m=1 \\ (a_i m, n) = d_i}}^n e\left(\frac{-bm}{n}\right).$$
The divisibility filter $(n / d_i) \mid k_i$ is required so that $k_i d_i / n$ is an integer. -/
theorem blockOrderedSolutionCount_eq_sum_divisors {n t : ℕ} (hn : 0 < n) (ks : Fin t → ℕ)
    (as : Fin t → ℤ) (b : ℤ) :
    (blockOrderedSolutionCount n ks as b : ℂ) =
      (1 / (n : ℂ)) *
        ∑ ds ∈ Fintype.piFinset (fun i : Fin t ↦ n.divisors.filter (fun d ↦ (n / d) ∣ ks i)),
          (∏ i : Fin t,
            ((ds i : ℂ) / ((ds i + ks i * ds i / n : ℕ) : ℂ)) *
              (Nat.choose (ds i + ks i * ds i / n) (ks i * ds i / n) : ℂ)) *
            ∑ m ∈ (Finset.Icc (1 : ℤ) n).filter (fun m ↦ ∀ i, Int.gcd (as i * m) n = ds i),
              expChar (-(b * m : ℝ) / n) := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  have hinv := arithFourierInv hn (isPeriodicArith_blockOrderedSolutionCount hn ks as) b
  have hdft : ∀ m : ℤ,
      arithDFT n (fun c ↦ (blockOrderedSolutionCount n ks as c : ℂ)) (-m) =
        ∏ i : Fin t,
          if (n / Int.gcd (as i * m) n) ∣ ks i then
            ((Int.gcd (as i * m) n : ℂ) /
                ((Int.gcd (as i * m) n + ks i * Int.gcd (as i * m) n / n : ℕ) : ℂ)) *
              (Nat.choose (Int.gcd (as i * m) n + ks i * Int.gcd (as i * m) n / n)
                (ks i * Int.gcd (as i * m) n / n) : ℂ)
          else 0 := fun m ↦ by
    rw [arithDFT_def]
    have hcongr : ∑ j ∈ Finset.Icc (1 : ℤ) n,
          (blockOrderedSolutionCount n ks as j : ℂ) * expChar (-(↑(-m) * (j : ℝ)) / n) =
        ∑ j ∈ Finset.Icc (1 : ℤ) n,
          (blockOrderedSolutionCount n ks as ((j : ZMod n).val : ℤ) : ℂ) *
            ZMod.stdAddChar ((j : ZMod n) * (m : ZMod n)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have harg_eq : (blockOrderedSolutionCount n ks as j : ℂ) =
          (blockOrderedSolutionCount n ks as ((j : ZMod n).val : ℤ) : ℂ) := by
        simp only [blockOrderedSolutionCount_eq_card, Int.cast_natCast, ZMod.natCast_zmod_val]
      have hexp_eq : expChar (-(↑(-m) * (j : ℝ)) / n) =
          ZMod.stdAddChar ((j : ZMod n) * (m : ZMod n)) := by
        have harg : -(↑(-m) * (j : ℝ)) / n = ((j * m : ℤ) : ℝ) / n := by push_cast; ring
        rw [harg, expChar_div_natCast_eq_stdAddChar, Int.cast_mul]
      rw [harg_eq, hexp_eq]
    rw [hcongr, sum_Icc_one_nat_eq_sum_zmod
      (fun x : ZMod n ↦ (blockOrderedSolutionCount n ks as (x.val : ℤ) : ℂ) *
        ZMod.stdAddChar (x * (m : ZMod n))),
      sum_blockOrderedSolutionCount_mul_stdAddChar]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    exact sum_antitone_expChar_eq_coeff_powerSeries hn (ks i) (as i) m
  have hsum_neg :
      ∑ j ∈ Finset.Icc (1 : ℤ) n,
        arithDFT n (fun c ↦ (blockOrderedSolutionCount n ks as c : ℂ)) j *
          expChar ((b * j : ℝ) / n) =
      ∑ m ∈ Finset.Icc (1 : ℤ) n,
        arithDFT n (fun c ↦ (blockOrderedSolutionCount n ks as c : ℂ)) (-m) *
          expChar (-(b * m : ℝ) / n) := by
    refine Finset.sum_nbij'
      (fun j : ℤ ↦ if j = n then (n : ℤ) else (n : ℤ) - j)
      (fun m : ℤ ↦ if m = n then (n : ℤ) else (n : ℤ) - m) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj ⊢; split_ifs <;> omega
    · intro m hm; rw [Finset.mem_Icc] at hm ⊢; split_ifs <;> omega
    · intro j hj; rw [Finset.mem_Icc] at hj; split_ifs <;> omega
    · intro m hm; rw [Finset.mem_Icc] at hm; split_ifs <;> omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      set m : ℤ := if j = n then (n : ℤ) else (n : ℤ) - j
      have hm_eq : (m : ZMod n) = -(j : ZMod n) := by
        dsimp [m]; split_ifs with hjn
        · subst hjn; simp
        · simp
      have hdft_eq : arithDFT n (fun c ↦ (blockOrderedSolutionCount n ks as c : ℂ)) j =
          arithDFT n (fun c ↦ (blockOrderedSolutionCount n ks as c : ℂ)) (-m) := by
        rw [arithDFT_def, arithDFT_def]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        congr 1
        have hexp_j : expChar (-(j * c : ℝ) / n) =
            ZMod.stdAddChar ((j : ZMod n) * -(c : ZMod n)) := by
          have harg : -(j * c : ℝ) / n = ((j * (-c) : ℤ) : ℝ) / n := by push_cast; ring
          rw [harg, expChar_div_natCast_eq_stdAddChar, Int.cast_mul, Int.cast_neg]
        have hexp_m : expChar (-(↑(-m) * (c : ℝ)) / n) =
            ZMod.stdAddChar ((-m : ZMod n) * -(c : ZMod n)) := by
          have harg : -(↑(-m) * (c : ℝ)) / n = (((-m) * (-c) : ℤ) : ℝ) / n := by push_cast; ring
          rw [harg, expChar_div_natCast_eq_stdAddChar, Int.cast_mul, Int.cast_neg, Int.cast_neg]
        rw [hexp_j, hexp_m, hm_eq, neg_neg]
      have hexp_bm : expChar ((b * j : ℝ) / n) = expChar (-(b * m : ℝ) / n) := by
        have hdiff : ∃ q : ℤ, ((b * j : ℝ) / n) - (-(b * m : ℝ) / n) = (q : ℝ) := by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
          dsimp [m]
          split_ifs with hjn
          · subst hjn
            refine ⟨2 * b, ?_⟩
            push_cast; field_simp; ring
          · refine ⟨b, ?_⟩
            push_cast; field_simp; ring
        obtain ⟨q, hq⟩ := hdiff
        have hsum : (b * j : ℝ) / n = -(b * m : ℝ) / n + (q : ℝ) := by linarith
        rw [hsum, expChar_add, expChar_intCast, mul_one]
      rw [hdft_eq, hexp_bm]
  rw [hinv, hsum_neg]
  congr 1
  simp_rw [hdft]
  let S := Fintype.piFinset (fun i : Fin t ↦ n.divisors.filter (fun d ↦ (n / d) ∣ ks i))
  let F : ℤ → Fin t → ℕ := fun m i ↦ Int.gcd (as i * m) n
  have hmaps : ∀ m ∈ Finset.Icc (1 : ℤ) n,
      (∏ i : Fin t,
        if (n / F m i) ∣ ks i then
          ((F m i : ℂ) / ((F m i + ks i * F m i / n : ℕ) : ℂ)) *
            (Nat.choose (F m i + ks i * F m i / n) (ks i * F m i / n) : ℂ)
        else 0) * expChar (-(b * m : ℝ) / n) =
      if F m ∈ S then
        (∏ i : Fin t,
          ((F m i : ℂ) / ((F m i + ks i * F m i / n : ℕ) : ℂ)) *
            (Nat.choose (F m i + ks i * F m i / n) (ks i * F m i / n) : ℂ)) *
          expChar (-(b * m : ℝ) / n)
      else 0 := fun m _ ↦ by
    by_cases hmS : F m ∈ S
    · have hall : ∀ i : Fin t, (n / F m i) ∣ ks i := fun i ↦
        (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hmS i)).2
      rw [ite_eq_left hmS]
      congr 1
      exact Finset.prod_congr rfl fun i _ ↦ ite_eq_left (hall i)
    · rw [ite_eq_right hmS]
      obtain ⟨i₀, hi₀⟩ : ∃ i : Fin t, ¬ (n / F m i) ∣ ks i := by
        by_contra! hall
        apply hmS
        rw [Fintype.mem_piFinset]
        intro i
        rw [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _), hn.ne'⟩, hall i⟩
      have hprod0 : (∏ i : Fin t,
          if (n / F m i) ∣ ks i then
            ((F m i : ℂ) / ((F m i + ks i * F m i / n : ℕ) : ℂ)) *
              (Nat.choose (F m i + ks i * F m i / n) (ks i * F m i / n) : ℂ)
          else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (ite_eq_right hi₀)
      rw [hprod0, zero_mul]
  rw [Finset.sum_congr rfl hmaps, ← Finset.sum_filter,
    ← Finset.sum_fiberwise_of_maps_to (g := F) (t := S)
      (fun m hm ↦ (Finset.mem_filter.mp hm).2)]
  refine Finset.sum_congr rfl fun ds hds ↦ ?_
  have hcongr : ∑ m ∈ ((Finset.Icc (1 : ℤ) n).filter (fun m ↦ F m ∈ S)).filter (fun m ↦ F m = ds),
        (∏ i : Fin t,
          ((F m i : ℂ) / ((F m i + ks i * F m i / n : ℕ) : ℂ)) *
            (Nat.choose (F m i + ks i * F m i / n) (ks i * F m i / n) : ℂ)) *
          expChar (-(b * m : ℝ) / n) =
      ∑ m ∈ (Finset.Icc (1 : ℤ) n).filter (fun m ↦ ∀ i, Int.gcd (as i * m) n = ds i),
        (∏ i : Fin t,
          ((ds i : ℂ) / ((ds i + ks i * ds i / n : ℕ) : ℂ)) *
            (Nat.choose (ds i + ks i * ds i / n) (ks i * ds i / n) : ℂ)) *
          expChar (-(b * m : ℝ) / n) := by
    refine Finset.sum_bij (fun m _ ↦ m) ?_ (fun _ _ _ _ h ↦ h) ?_ ?_
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_filter] at hm
      exact Finset.mem_filter.mpr ⟨hm.1.1, fun i ↦ congrFun hm.2 i⟩
    · intro m hm
      rw [Finset.mem_filter] at hm
      have hF : F m = ds := funext hm.2
      have hms : F m ∈ S := hF ▸ hds
      exact ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hm.1, hms⟩, hF⟩, rfl⟩
    · intro m hm
      rw [Finset.mem_filter, Finset.mem_filter] at hm
      have hF : F m = ds := funext fun i ↦ congrFun hm.2 i
      rw [hF]
  rw [hcongr, ← Finset.mul_sum]

/-- **Blockwise order-restricted congruence (equal-gcd vanishing case, repaired)**: for $n > 0$,
$t \ge 1$, and coefficients $a_1, \dots, a_t \in \mathbb{Z}$ with $\gcd(a_i, n) = f$ for all
$i$, if $f \nmid b$, then $M_n(k_1, \dots, k_t, a_1, \dots, a_t, b) = 0$. -/
theorem blockOrderedSolutionCount_eq_zero_of_not_dvd_gcd {n t : ℕ} (hn : 0 < n) (ht : 1 ≤ t)
    (ks : Fin t → ℕ) {as : Fin t → ℤ} {f : ℕ} (hf : ∀ i : Fin t, Int.gcd (as i) n = f)
    {b : ℤ} (hb : ¬ (f : ℤ) ∣ b) :
    blockOrderedSolutionCount n ks as b = 0 := by
  classical
  have : NeZero n := ⟨hn.ne'⟩
  rw [blockOrderedSolutionCount_eq_card, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro x _ hx
  have hf_dvd_n : (f : ℤ) ∣ n := (hf ⟨0, ht⟩) ▸ Int.gcd_dvd_right (as ⟨0, ht⟩) n
  have hf_dvd_a : ∀ i : Fin t, (f : ℤ) ∣ as i := fun i ↦ (hf i) ▸ Int.gcd_dvd_left (as i) n
  have hdvd_n : (n : ℤ) ∣ (∑ i : Fin t, as i * ∑ j : Fin (ks i), (x i j).val) - b := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero, Int.cast_sum]
    simpa only [Int.cast_mul, Int.cast_sum, Nat.cast_sum, Int.cast_natCast,
      ZMod.natCast_zmod_val] using hx.2
  have hf_sub : (f : ℤ) ∣ (∑ i : Fin t, as i * ∑ j : Fin (ks i), (x i j).val) - b :=
    hf_dvd_n.trans hdvd_n
  have hf_sum : (f : ℤ) ∣ ∑ i : Fin t, as i * ∑ j : Fin (ks i), (x i j).val :=
    Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_left (hf_dvd_a i) _
  exact hb ((Int.dvd_iff_dvd_of_dvd_sub hf_sub).mp hf_sum)

private lemma int_gcd_mul_eq_mul_gcd_of_gcd_eq {n f : ℕ} (hn : 0 < n) {a : ℤ}
    (ha : Int.gcd a n = f) (m : ℤ) :
    Int.gcd (a * m) n = f * Int.gcd m ((n / f : ℕ) : ℤ) := by
  have hf_dvd : f ∣ n := ha ▸ Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right a n)
  have hf_pos : 0 < f := Nat.pos_of_dvd_of_pos hf_dvd hn
  set q₀ := n / f
  have hfq₀ : f * q₀ = n := Nat.mul_div_cancel' hf_dvd
  set a' := a / (f : ℤ)
  have ha' : (f : ℤ) * a' = a := Int.mul_ediv_cancel' (ha ▸ Int.gcd_dvd_left a n)
  have hcop : Nat.Coprime a'.natAbs q₀ := by
    have hmul : f * Int.gcd a' q₀ = f := by
      have hgm := Int.gcd_mul_left (f : ℤ) a' (q₀ : ℤ)
      rw [Int.natAbs_natCast] at hgm
      calc f * Int.gcd a' q₀ = Int.gcd ((f : ℤ) * a') ((f : ℤ) * (q₀ : ℤ)) := hgm.symm
        _ = f := by rw [ha', show (f : ℤ) * (q₀ : ℤ) = (n : ℤ) by exact_mod_cast hfq₀, ha]
    exact Nat.eq_of_mul_eq_mul_left hf_pos (hmul.trans (mul_one f).symm)
  have hgm := Int.gcd_mul_left (f : ℤ) (a' * m) (q₀ : ℤ)
  rw [Int.natAbs_natCast, show (f : ℤ) * (a' * m) = a * m by rw [← mul_assoc, ha'],
    show (f : ℤ) * (q₀ : ℤ) = (n : ℤ) by exact_mod_cast hfq₀] at hgm
  rw [hgm]
  congr 1
  change (a' * m).natAbs.gcd q₀ = m.natAbs.gcd q₀
  rw [Int.natAbs_mul]
  exact hcop.gcd_mul_left_cancel m.natAbs

private lemma dvd_fold_nat_gcd_iff {ι : Type*} (s : Finset ι) (f : ι → ℕ) (d : ℕ) :
    d ∣ s.fold Nat.gcd 0 f ↔ ∀ i ∈ s, d ∣ f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.fold_insert hj, Nat.dvd_gcd_iff, ih]
    simp only [Finset.mem_insert, forall_eq_or_imp]

/-- **Blockwise order-restricted congruence (equal-gcd divisible case, repaired)**: for $n > 0$,
$t \ge 1$, $\gcd(a_i, n) = f$ for all $i$, and $f \mid b$,
$$M_n(k_1, \dots, k_t, a_1, \dots, a_t, b) = \frac{f}{n}
\sum_{d \mid \gcd(n/f, k_1, \dots, k_t)} \frac{n^t}{\prod_{i=1}^t (n + k_i)}
\prod_{i=1}^t \binom{(n + k_i) / d}{k_i / d} C_d\left(\frac{b}{f}\right).$$ -/
theorem blockOrderedSolutionCount_of_common_gcd {n t : ℕ} (hn : 0 < n) (ht : 1 ≤ t)
    (ks : Fin t → ℕ) {as : Fin t → ℤ} {f : ℕ} (hf : ∀ i : Fin t, Int.gcd (as i) n = f)
    {b : ℤ} (hb : (f : ℤ) ∣ b) :
    (blockOrderedSolutionCount n ks as b : ℂ) =
      ((f : ℂ) / n) *
        ∑ d ∈ (Nat.gcd (n / f) (Finset.univ.fold Nat.gcd 0 ks)).divisors,
          ((n : ℂ) ^ t / ∏ i : Fin t, ((n + ks i : ℕ) : ℂ)) *
            (∏ i : Fin t, (Nat.choose ((n + ks i) / d) (ks i / d) : ℂ)) *
            (ZMod.intRamanujanSum d (b / f) : ℂ) := by
  classical
  have hf_dvd : f ∣ n := (hf ⟨0, ht⟩) ▸ Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _)
  have hf_pos : 0 < f := Nat.pos_of_dvd_of_pos hf_dvd hn
  set q₀ := n / f
  have hfq₀ : f * q₀ = n := Nat.mul_div_cancel' hf_dvd
  have hq₀_pos : 0 < q₀ := Nat.pos_of_ne_zero (right_ne_zero_of_mul (hfq₀ ▸ hn.ne'))
  rw [blockOrderedSolutionCount_eq_sum_divisors hn ks as b]
  let S := Fintype.piFinset (fun i : Fin t ↦ n.divisors.filter (fun d ↦ (n / d) ∣ ks i))
  let D := (Nat.gcd q₀ (Finset.univ.fold Nat.gcd 0 ks)).divisors
  have hS_term : ∀ ds ∈ S,
      (∏ i : Fin t,
        ((ds i : ℂ) / ((ds i + ks i * ds i / n : ℕ) : ℂ)) *
          (Nat.choose (ds i + ks i * ds i / n) (ks i * ds i / n) : ℂ)) *
        (∑ m ∈ (Finset.Icc (1 : ℤ) n).filter (fun m ↦ ∀ i, Int.gcd (as i * m) n = ds i),
          expChar (-(b * m : ℝ) / n)) =
      if ∃ d ∈ D, ds = fun _ ↦ n / d then
        let d := n / ds ⟨0, ht⟩
        ((n : ℂ) ^ t / ∏ i : Fin t, ((n + ks i : ℕ) : ℂ)) *
          (∏ i : Fin t, (Nat.choose ((n + ks i) / d) (ks i / d) : ℂ)) *
          ((f : ℂ) * (ZMod.intRamanujanSum d (b / f) : ℂ))
      else 0 := fun ds hds ↦ by
    by_cases hconst : ∃ d ∈ D, ds = fun _ ↦ n / d
    · rw [ite_eq_left hconst]
      rcases hconst with ⟨d, hdD, rfl⟩
      have hd_dvd_gcd : d ∣ Nat.gcd q₀ (Finset.univ.fold Nat.gcd 0 ks) :=
        (Nat.mem_divisors.mp hdD).1
      have hd_dvd_q₀ : d ∣ q₀ := hd_dvd_gcd.trans (Nat.gcd_dvd_left _ _)
      have hd_dvd_ks : ∀ i : Fin t, d ∣ ks i := fun i ↦
        (dvd_fold_nat_gcd_iff Finset.univ ks d).mp
          (hd_dvd_gcd.trans (Nat.gcd_dvd_right _ _)) i (Finset.mem_univ i)
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd_q₀ hq₀_pos
      have hd_dvd_n : d ∣ n := hd_dvd_q₀.trans (Nat.div_dvd_of_dvd hf_dvd)
      set g := q₀ / d
      have hgd : g * d = q₀ := Nat.div_mul_cancel hd_dvd_q₀
      have hfg : f * g = n / d := by
        have h1 : (f * g) * d = n := by
          calc (f * g) * d = f * (g * d) := by ring
            _ = f * q₀ := by rw [hgd]
            _ = n := hfq₀
        exact (Nat.div_eq_of_eq_mul_left hd_pos h1.symm).symm
      have hnn : n / (n / d) = d := Nat.div_div_self hd_dvd_n hn.ne'
      have hfilt_m : (Finset.Icc (1 : ℤ) n).filter
            (fun m ↦ ∀ i : Fin t, Int.gcd (as i * m) n = n / d) =
          (Finset.Icc (1 : ℤ) n).filter (fun m ↦ Int.gcd m (q₀ : ℤ) = g) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_Icc]
        constructor
        · rintro ⟨hm, hall⟩
          refine ⟨hm, ?_⟩
          have h0 := hall ⟨0, ht⟩
          rw [int_gcd_mul_eq_mul_gcd_of_gcd_eq hn (hf ⟨0, ht⟩)] at h0
          change f * Int.gcd m (q₀ : ℤ) = n / d at h0
          rw [← hfg] at h0
          exact Nat.eq_of_mul_eq_mul_left hf_pos h0
        · rintro ⟨hm, hmg⟩
          refine ⟨hm, fun i ↦ ?_⟩
          rw [int_gcd_mul_eq_mul_gcd_of_gcd_eq hn (hf i)]
          change f * Int.gcd m (q₀ : ℤ) = n / d
          rw [hmg, hfg]
      have hsum_m :
          ∑ m ∈ (Finset.Icc (1 : ℤ) n).filter (fun m ↦ Int.gcd m (q₀ : ℤ) = g),
            expChar (-(b * m : ℝ) / n) =
          (f : ℂ) * (ZMod.intRamanujanSum (q₀ / g) (b / f) : ℂ) :=
        sum_Icc_filter_gcd_expChar hn hf_pos hf_dvd (Nat.div_dvd_of_dvd hd_dvd_q₀) hb
      have hqg : q₀ / g = d := Nat.div_div_self hd_dvd_q₀ hq₀_pos.ne'
      dsimp only
      rw [hfilt_m, hsum_m, hqg, hnn]
      have hprod_factor :
          (∏ i : Fin t,
            (((n / d : ℕ) : ℂ) / ((n / d + ks i * (n / d) / n : ℕ) : ℂ)) *
              (Nat.choose (n / d + ks i * (n / d) / n) (ks i * (n / d) / n) : ℂ)) =
          ((n : ℂ) ^ t / ∏ i : Fin t, ((n + ks i : ℕ) : ℂ)) *
            (∏ i : Fin t, (Nat.choose ((n + ks i) / d) (ks i / d) : ℂ)) := by
        have hterm : ∀ i : Fin t,
            (((n / d : ℕ) : ℂ) / ((n / d + ks i * (n / d) / n : ℕ) : ℂ)) *
              (Nat.choose (n / d + ks i * (n / d) / n) (ks i * (n / d) / n) : ℂ) =
            ((n : ℂ) / ((n + ks i : ℕ) : ℂ)) *
              (Nat.choose ((n + ks i) / d) (ks i / d) : ℂ) := fun i ↦ by
          have hk_mul : ks i * (n / d) / n = ks i / d := by
            obtain ⟨r, hr⟩ := hd_dvd_ks i
            rw [hr, Nat.mul_div_cancel_left r hd_pos]
            have hnd : n / d * d = n := Nat.div_mul_cancel hd_dvd_n
            calc (d * r) * (n / d) / n = ((n / d * d) * r) / n := by ring_nf
              _ = (n * r) / n := by rw [hnd]
              _ = r := Nat.mul_div_cancel_left r hn
          have hadd_div : n / d + ks i / d = (n + ks i) / d := by
            obtain ⟨u, hu⟩ := hd_dvd_n
            obtain ⟨v, hv⟩ := hd_dvd_ks i
            rw [hu, hv, Nat.mul_div_cancel_left u hd_pos, Nat.mul_div_cancel_left v hd_pos,
              ← mul_add, Nat.mul_div_cancel_left _ hd_pos]
          have hnd_eq : ((n / d : ℕ) : ℂ) = (n : ℂ) / (d : ℂ) := by
            rw [eq_div_iff (Nat.cast_ne_zero.mpr hd_pos.ne')]
            exact_mod_cast Nat.div_mul_cancel hd_dvd_n
          have hnkd_eq : (((n + ks i) / d : ℕ) : ℂ) = ((n + ks i : ℕ) : ℂ) / (d : ℂ) := by
            rw [eq_div_iff (Nat.cast_ne_zero.mpr hd_pos.ne')]
            exact_mod_cast Nat.div_mul_cancel (Nat.dvd_add hd_dvd_n (hd_dvd_ks i))
          have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
          have hnk0 : ((n + ks i : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          rw [hk_mul, hadd_div, hnd_eq, hnkd_eq]
          congr 1
          field_simp
        rw [Finset.prod_congr rfl fun i _ ↦ hterm i, Finset.prod_mul_distrib,
          Finset.prod_div_distrib, Finset.prod_const, Finset.card_fin]
      rw [hprod_factor]
    · rw [ite_eq_right hconst]
      have hfilt_empty : (Finset.Icc (1 : ℤ) n).filter
          (fun m ↦ ∀ i, Int.gcd (as i * m) n = ds i) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro m _ hall
        apply hconst
        set g := Int.gcd m (q₀ : ℤ)
        have hg_dvd_q₀ : g ∣ q₀ := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right m q₀)
        have hds_eq : ∀ i : Fin t, ds i = f * g := fun i ↦
          (hall i).symm.trans (int_gcd_mul_eq_mul_gcd_of_gcd_eq hn (hf i) m)
        set d := q₀ / g
        have hfg_dvd_n : f * g ∣ n := hfq₀ ▸ Nat.mul_dvd_mul_left f hg_dvd_q₀
        have hd_eq : n / (f * g) = d := by
          have h1 : (f * g) * d = n := by
            calc (f * g) * d = f * (g * (q₀ / g)) := by ring
              _ = f * q₀ := by rw [Nat.mul_div_cancel' hg_dvd_q₀]
              _ = n := hfq₀
          have hfg_pos : 0 < f * g := Nat.pos_of_dvd_of_pos hfg_dvd_n hn
          exact Nat.div_eq_of_eq_mul_right hfg_pos h1.symm
        have hd_dvd_q₀ : d ∣ q₀ := Nat.div_dvd_of_dvd hg_dvd_q₀
        have hd_dvd_ks : ∀ i : Fin t, d ∣ ks i := fun i ↦ by
          have hi := (Finset.mem_filter.mp (Fintype.mem_piFinset.mp hds i)).2
          rwa [hds_eq i, hd_eq] at hi
        have hd_mem : d ∈ D := by
          rw [Nat.mem_divisors]
          refine ⟨Nat.dvd_gcd hd_dvd_q₀ ((dvd_fold_nat_gcd_iff Finset.univ ks d).mpr
            fun i _ ↦ hd_dvd_ks i), Nat.ne_of_gt (Nat.gcd_pos_of_pos_left _ hq₀_pos)⟩
        refine ⟨d, hd_mem, funext fun i ↦ ?_⟩
        rw [hds_eq i, ← hd_eq, Nat.div_div_self hfg_dvd_n hn.ne']
      rw [hfilt_empty, Finset.sum_empty, mul_zero]
  rw [Finset.sum_congr rfl hS_term, ← Finset.sum_filter]
  have hinter : S.filter (fun ds ↦ ∃ d ∈ D, ds = fun _ ↦ n / d) =
      D.image (fun d _ ↦ n / d) := by
    ext ds
    simp only [Finset.mem_filter, Finset.mem_image, S, D]
    constructor
    · rintro ⟨_, d, hd, rfl⟩; exact ⟨d, hd, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      refine ⟨Fintype.mem_piFinset.mpr fun i ↦ ?_, d, hd, rfl⟩
      have hd_dvd_gcd := (Nat.mem_divisors.mp hd).1
      have hd_dvd_q₀ : d ∣ q₀ := hd_dvd_gcd.trans (Nat.gcd_dvd_left _ _)
      have hd_dvd_n : d ∣ n := hd_dvd_q₀.trans (Nat.div_dvd_of_dvd hf_dvd)
      have hd_dvd_ki : d ∣ ks i := (dvd_fold_nat_gcd_iff Finset.univ ks d).mp
        (hd_dvd_gcd.trans (Nat.gcd_dvd_right _ _)) i (Finset.mem_univ i)
      rw [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨⟨Nat.div_dvd_of_dvd hd_dvd_n, hn.ne'⟩, by
        rwa [Nat.div_div_self hd_dvd_n hn.ne']⟩
  have hsum_img :
      (∑ ds ∈ S.filter (fun ds ↦ ∃ d ∈ D, ds = fun _ ↦ n / d),
        ((n : ℂ) ^ t / ∏ i : Fin t, ((n + ks i : ℕ) : ℂ)) *
          (∏ i : Fin t, (Nat.choose ((n + ks i) / (n / ds ⟨0, ht⟩))
            (ks i / (n / ds ⟨0, ht⟩)) : ℂ)) *
          ((f : ℂ) * (ZMod.intRamanujanSum (n / ds ⟨0, ht⟩) (b / f) : ℂ))) =
      ∑ d ∈ D,
        ((n : ℂ) ^ t / ∏ i : Fin t, ((n + ks i : ℕ) : ℂ)) *
          (∏ i : Fin t, (Nat.choose ((n + ks i) / d) (ks i / d) : ℂ)) *
          ((f : ℂ) * (ZMod.intRamanujanSum d (b / f) : ℂ)) := by
    rw [hinter, Finset.sum_image]
    · refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hd_dvd_n : d ∣ n := ((Nat.mem_divisors.mp hd).1.trans (Nat.gcd_dvd_left _ _)).trans
        (Nat.div_dvd_of_dvd hf_dvd)
      rw [Nat.div_div_self hd_dvd_n hn.ne']
    · intro d₁ hd₁ d₂ hd₂ heq
      have h1 : d₁ ∣ n := ((Nat.mem_divisors.mp hd₁).1.trans (Nat.gcd_dvd_left _ _)).trans
        (Nat.div_dvd_of_dvd hf_dvd)
      have h2 : d₂ ∣ n := ((Nat.mem_divisors.mp hd₂).1.trans (Nat.gcd_dvd_left _ _)).trans
        (Nat.div_dvd_of_dvd hf_dvd)
      have hval := congrFun heq ⟨0, ht⟩
      have hdiv := congrArg (n / ·) hval
      rwa [Nat.div_div_self h1 hn.ne', Nat.div_div_self h2 hn.ne'] at hdiv
  rw [hsum_img, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  ring

/-! ### Errata Counterexamples for Theorem 3 -/

private lemma intRamanujanSum_two_one : (ZMod.intRamanujanSum 2 1 : ℂ) = -1 := by
  rw [← sum_Icc_isCoprime_expChar_eq_intRamanujanSum 2 1]
  have hf : (Finset.Icc 1 2).filter (Nat.Coprime · 2) = {1} := by decide
  rw [hf, Finset.sum_singleton]
  have harg : (((1 : ℕ) : ℝ) * ((1 : ℤ) : ℝ)) / (2 : ℕ) = 1 / 2 := by norm_num
  rw [harg, expChar_def, show (2 : ℂ) * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) =
    Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

private lemma intRamanujanSum_two_two : (ZMod.intRamanujanSum 2 2 : ℂ) = 1 := by
  rw [← sum_Icc_isCoprime_expChar_eq_intRamanujanSum 2 2]
  have hf : (Finset.Icc 1 2).filter (Nat.Coprime · 2) = {1} := by decide
  rw [hf, Finset.sum_singleton]
  have harg : (((1 : ℕ) : ℝ) * ((2 : ℤ) : ℝ)) / (2 : ℕ) = ((1 : ℤ) : ℝ) := by norm_num
  rw [harg, expChar_intCast]

private lemma blockOrderedSolutionCount_single_two_eq_card_pairs {n : ℕ} [NeZero n] (a b : ℤ) :
    blockOrderedSolutionCount n ![2] ![a] b =
      #((Finset.univ : Finset (Fin n × Fin n)).filter
        (fun p ↦ p.2 ≤ p.1 ∧ (a * ((p.1.1 : ℤ) + (p.2.1 : ℤ)) - b) % (n : ℤ) = 0)) := by
  classical
  have hks : ![2] = (fun _ : Fin 1 ↦ 2) := funext fun i ↦ by fin_cases i; rfl
  have has : ![a] = (fun _ : Fin 1 ↦ a) := funext fun i ↦ by fin_cases i; rfl
  rw [hks, has, blockOrderedSolutionCount_single_eq_card_fin]
  let e : (Fin 2 → Fin n) ≃ (Fin n × Fin n) :=
    { toFun := fun x ↦ (x 0, x 1)
      invFun := fun p ↦ ![p.1, p.2]
      left_inv := fun x ↦ funext fun j ↦ by fin_cases j <;> rfl
      right_inv := fun _ ↦ rfl }
  have he0 : ∀ p : Fin n × Fin n, e.symm p 0 = p.1 := fun _ ↦ rfl
  have he1 : ∀ p : Fin n × Fin n, e.symm p 1 = p.2 := fun _ ↦ rfl
  refine Finset.card_bij (fun x _ ↦ e x) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro x hx
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ _, hx.2.1 (by decide : (0 : Fin 2) ≤ 1), ?_⟩
    rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
      sub_eq_zero, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_natCast]
    have hsum := hx.2.2
    rw [Fin.sum_univ_two] at hsum
    dsimp only [e]
    rw [mul_add]
    exact hsum
  · intro p hp
    rw [Finset.mem_filter] at hp
    refine ⟨e.symm p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, e.apply_symm_apply p⟩
    · intro i j hij
      fin_cases i <;> fin_cases j
      · exact le_rfl
      · exact hp.2.1
      · exact absurd hij (by decide)
      · exact le_rfl
    · have hmod : (a * ((p.1.1 : ℤ) + (p.2.1 : ℤ)) - b) % (n : ℤ) = 0 := hp.2.2
      rw [← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub,
        sub_eq_zero, Int.cast_mul, Int.cast_add, Int.cast_natCast, Int.cast_natCast, mul_add]
        at hmod
      rw [Fin.sum_univ_two, he0, he1]
      exact hmod

/-- **Erratum witness for the omitted block-divisor filter**: at $n = 6$, $k_1 = 2$, $a_1 = 2$,
and $m = 1$, $d_1 = \gcd(a_1 m, n) = 2$ divides $n$, yet $(n / d_1) = 3 \nmid k_1 = 2$, so the
ratio $k_1 d_1 / n = 4 / 6 \notin \mathbb{Z}$ and the explicit $(n / d_i) \mid k_i$ filter is
necessary. -/
theorem counterexample_perm_thm_part1_missing_filter :
    let n : ℕ := 6
    let k₁ : ℕ := 2
    let a₁ : ℤ := 2
    let m : ℤ := 1
    let d₁ := Int.gcd (a₁ * m) n
    d₁ = 2 ∧ d₁ ∣ n ∧ ¬ (n / d₁) ∣ k₁ ∧
      ¬ ∃ z : ℤ, (z : ℚ) = ((k₁ : ℚ) * (d₁ : ℚ)) / (n : ℚ) := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  rintro ⟨z, hz⟩
  have h3 : (3 : ℚ) * (z : ℚ) = 2 := by linarith
  have h3z : 3 * z = 2 := by exact_mod_cast h3
  omega

/-- **Erratum witness for the equal-gcd non-divisible case**: at $n = 4, t = 1, k_1 = 2,
a_1 = 2, b = 1$, we have $f = \gcd(2, 4) = 2 \nmid 1$, so $M_4(2, 2, 1) = 0$, whereas the
unedited printed formula without the $f \mid b$ guard and with $C_d(b)$ evaluates to $4 \ne 0$. -/
theorem counterexample_perm_thm_part2_not_dvd :
    blockOrderedSolutionCount 4 ![2] ![2] 1 = 0 ∧
      ¬ (Int.gcd (2 : ℤ) 4 : ℤ) ∣ 1 ∧
      ((2 : ℂ) / 4) *
        ∑ d ∈ (Nat.gcd (4 / 2) (Finset.univ.fold Nat.gcd 0 ![2])).divisors,
          ((4 : ℂ) ^ 1 / ∏ i : Fin 1, ((4 + ![2] i : ℕ) : ℂ)) *
            (∏ i : Fin 1, (Nat.choose ((4 + ![2] i) / d) (![2] i / d) : ℂ)) *
            (ZMod.intRamanujanSum d 1 : ℂ) = 4 := by
  have hcount : blockOrderedSolutionCount 4 ![2] ![2] 1 = 0 :=
    blockOrderedSolutionCount_eq_zero_of_not_dvd_gcd (by decide) (by decide) ![2]
      (as := ![2]) (f := 2) (fun i ↦ by fin_cases i; decide) (by decide)
  have hfold : Finset.univ.fold Nat.gcd 0 ![2] = 2 := by decide
  have hsum : (∑ d ∈ (Nat.gcd (4 / 2) (Finset.univ.fold Nat.gcd 0 ![2])).divisors,
      ((4 : ℂ) ^ 1 / ∏ i : Fin 1, ((4 + ![2] i : ℕ) : ℂ)) *
        (∏ i : Fin 1, (Nat.choose ((4 + ![2] i) / d) (![2] i / d) : ℂ)) *
        (ZMod.intRamanujanSum d 1 : ℂ)) = 8 := by
    rw [hfold]
    have hdiv : (Nat.gcd (4 / 2) 2).divisors = {1, 2} := by decide
    have hc1 : (ZMod.intRamanujanSum 1 1 : ℂ) = 1 := by simp
    have hc2 : (ZMod.intRamanujanSum 2 1 : ℂ) = -1 := intRamanujanSum_two_one
    rw [hdiv, Finset.sum_pair (by decide)]
    simp only [pow_one, Fin.prod_univ_one, Matrix.cons_val_zero]
    rw [hc1, hc2]
    norm_num [Nat.choose]
  refine ⟨hcount, by decide, ?_⟩
  rw [hsum]
  norm_num

/-- **Erratum witness for the unedited Ramanujan-sum argument in block-ordered counts**: at
$n = 4, t = 1, k_1 = 2, a_1 = 2, b = 2$, we have $f = \gcd(2, 4) = 2 \mid 2$ and
$M_4(2, 2, 2) = 4$, whereas the unedited printed formula with $C_d(b)$ evaluates to $6 \ne 4$. -/
theorem counterexample_perm_thm_part2_unedited_ramanujan :
    blockOrderedSolutionCount 4 ![2] ![2] 2 = 4 ∧
      ((2 : ℂ) / 4) *
        ∑ d ∈ (Nat.gcd (4 / 2) (Finset.univ.fold Nat.gcd 0 ![2])).divisors,
          ((4 : ℂ) ^ 1 / ∏ i : Fin 1, ((4 + ![2] i : ℕ) : ℂ)) *
            (∏ i : Fin 1, (Nat.choose ((4 + ![2] i) / d) (![2] i / d) : ℂ)) *
            (ZMod.intRamanujanSum d 2 : ℂ) = 6 := by
  have hcount : blockOrderedSolutionCount 4 ![2] ![2] 2 = 4 := by
    rw [blockOrderedSolutionCount_single_two_eq_card_pairs]
    decide
  have hfold : Finset.univ.fold Nat.gcd 0 ![2] = 2 := by decide
  have hsum : (∑ d ∈ (Nat.gcd (4 / 2) (Finset.univ.fold Nat.gcd 0 ![2])).divisors,
      ((4 : ℂ) ^ 1 / ∏ i : Fin 1, ((4 + ![2] i : ℕ) : ℂ)) *
        (∏ i : Fin 1, (Nat.choose ((4 + ![2] i) / d) (![2] i / d) : ℂ)) *
        (ZMod.intRamanujanSum d 2 : ℂ)) = 12 := by
    rw [hfold]
    have hdiv : (Nat.gcd (4 / 2) 2).divisors = {1, 2} := by decide
    have hc1 : (ZMod.intRamanujanSum 1 2 : ℂ) = 1 := by simp
    have hc2 : (ZMod.intRamanujanSum 2 2 : ℂ) = 1 := intRamanujanSum_two_two
    rw [hdiv, Finset.sum_pair (by decide)]
    simp only [pow_one, Fin.prod_univ_one, Matrix.cons_val_zero]
    rw [hc1, hc2]
    norm_num [Nat.choose]
  refine ⟨hcount, ?_⟩
  rw [hsum]
  norm_num

/-! ### Specializations (Bibak and Lehmer) and Numerical Benchmarks -/

/-- **Bibak's single-block formula** (`t = 1, a_1 = 1`): for $n > 0$, $k \in \mathbb{N}$, and
$b \in \mathbb{Z}$,
$$M_n(k, 1, b) = \frac{1}{n + k} \sum_{d \mid \gcd(n, k)} \binom{(n + k) / d}{k / d} C_d(b).$$ -/
theorem blockOrderedSolutionCount_single_one {n : ℕ} (hn : 0 < n) (k : ℕ) (b : ℤ) :
    (blockOrderedSolutionCount n ![k] ![1] b : ℂ) =
      (1 / ((n + k : ℕ) : ℂ)) *
        ∑ d ∈ (Nat.gcd n k).divisors,
          (Nat.choose ((n + k) / d) (k / d) : ℂ) * (ZMod.intRamanujanSum d b : ℂ) := by
  have hthm := blockOrderedSolutionCount_of_common_gcd hn (by decide : 1 ≤ 1) ![k]
    (as := ![1]) (f := 1) (fun i ↦ by fin_cases i; simp) (one_dvd b)
  have hfold : Finset.univ.fold Nat.gcd 0 ![k] = k := by simp [Nat.gcd_zero_right]
  simp only [Nat.cast_one, Int.ediv_one, Nat.div_one] at hthm
  rw [hthm, hfold, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  simp only [pow_one, Fin.prod_univ_one, Matrix.cons_val_zero]
  field_simp

/-- **Reduction of `blockOrderedSolutionCount` at $k_i = 1$ to `linearCongruenceCount`**
(Lehmer's theorem): when all block sizes equal $1$, ordering is vacuous and
$M_n(1, \dots, 1, a_1, \dots, a_t, b) = L_n(b; a_1, \dots, a_t)$, which equals
$\gcd(a_1, \dots, a_t, n) n^{t - 1}$ if $\gcd(a_1, \dots, a_t, n) \mid b$ and $0$ otherwise. -/
theorem blockOrderedSolutionCount_ones_eq_linearCongruenceCount {n t : ℕ} (as : Fin t → ℤ)
    (b : ℤ) :
    blockOrderedSolutionCount n (fun _ ↦ 1) as b = linearCongruenceCount n b as := by
  classical
  by_cases hn : 0 < n
  · have : NeZero n := ⟨hn.ne'⟩
    rw [blockOrderedSolutionCount_eq_card, linearCongruenceCount_eq_card]
    let e : ((i : Fin t) → Fin 1 → ZMod n) ≃ (Fin t → ZMod n) :=
      { toFun := fun x i ↦ x i 0
        invFun := fun y i _ ↦ y i
        left_inv := fun x ↦ funext fun i ↦ funext fun j ↦ by rw [Subsingleton.elim j 0]
        right_inv := fun _ ↦ rfl }
    refine Finset.card_bij (fun x _ ↦ e x) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
    · intro x hx
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      simpa [e, isLinearCongruenceSol_def, Fin.sum_univ_one] using hx.2.2
    · intro y hy
      rw [Finset.mem_filter] at hy
      refine ⟨e.symm y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i j₁ j₂ _ ↦ by
        rw [Subsingleton.elim j₁ j₂], ?_⟩, e.apply_symm_apply y⟩
      simpa [e, isLinearCongruenceSol_def, Fin.sum_univ_one] using hy.2
  · have hn0 : n = 0 := by omega
    subst hn0
    simp

/-- When $n > 0$, $t \ge 1$, and $\gcd(a_i, n) = f$ for all $i$,
$M_n(1, \dots, 1, a_1, \dots, a_t, b) = f n^{t - 1}$ if $f \mid b$ and $0$ otherwise. -/
theorem blockOrderedSolutionCount_ones_of_common_gcd {n t : ℕ} (hn : 0 < n) (ht : 1 ≤ t)
    {as : Fin t → ℤ} {f : ℕ} (hf : ∀ i : Fin t, Int.gcd (as i) n = f) (b : ℤ) :
    blockOrderedSolutionCount n (fun _ ↦ 1) as b =
      if (f : ℤ) ∣ b then f * n ^ (t - 1) else 0 := by
  have : NeZero n := ⟨hn.ne'⟩
  have hℓ : coeffModGcd n as = f := by
    apply Nat.dvd_antisymm
    · rw [← hf ⟨0, ht⟩]
      refine Nat.dvd_gcd ?_ (coeffModGcd_dvd_left n as)
      exact Int.natCast_dvd.mp (coeffModGcd_dvd_coeff n as ⟨0, ht⟩)
    · rw [dvd_coeffModGcd_iff]
      refine ⟨(hf ⟨0, ht⟩) ▸ Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right _ _), fun i ↦ ?_⟩
      exact (hf i) ▸ Int.gcd_dvd_left (as i) n
  rw [blockOrderedSolutionCount_ones_eq_linearCongruenceCount]
  by_cases hfb : (f : ℤ) ∣ b
  · rw [ite_eq_left hfb, linearCongruenceCount_of_dvd hn ht (hℓ ▸ hfb), hℓ]
  · rw [ite_eq_right hfb, linearCongruenceCount_eq_zero_of_not_dvd (hℓ ▸ hfb)]

/-- **Modulo 6 illustration**: $M_6(2, 2, 2, 3, 5) = 63$, counting solutions to
$2(x_1 + x_2) + 3(x_3 + x_4) \equiv 5 \pmod 6$ with $x_1 \ge x_2$ and $x_3 \ge x_4$. -/
theorem blockOrderedSolutionCount_benchmark_mod_six :
    blockOrderedSolutionCount 6 ![2, 2] ![2, 3] 5 = 63 := by
  classical
  have hthm := blockOrderedSolutionCount_eq_sum_divisors (by decide : 0 < 6) ![2, 2] ![2, 3] 5
  simp only [Nat.cast_ofNat, Int.cast_ofNat] at hthm
  let S := Fintype.piFinset (fun i : Fin 2 ↦ (Nat.divisors 6).filter (fun d ↦ (6 / d) ∣ ![2, 2] i))
  let F : ℤ → Fin 2 → ℕ := fun m i ↦ Int.gcd (![2, 3] i * m) 6
  let coef : (Fin 2 → ℕ) → ℂ := fun ds ↦
    ∏ i : Fin 2,
      ((ds i : ℂ) / ((ds i + ![2, 2] i * ds i / 6 : ℕ) : ℂ)) *
        (Nat.choose (ds i + ![2, 2] i * ds i / 6) (![2, 2] i * ds i / 6) : ℂ)
  have hswap :
      (∑ ds ∈ S, coef ds *
          ∑ m ∈ (Finset.Icc (1 : ℤ) 6).filter (fun m ↦ ∀ i, Int.gcd (![2, 3] i * m) 6 = ds i),
            expChar (-(5 * (m : ℝ)) / 6)) =
        ∑ m ∈ Finset.Icc (1 : ℤ) 6,
          if F m ∈ S then coef (F m) * expChar (-(5 * (m : ℝ)) / 6) else 0 := by
    have hrewrite :
        (∑ ds ∈ S, coef ds *
            ∑ m ∈ (Finset.Icc (1 : ℤ) 6).filter (fun m ↦ ∀ i, Int.gcd (![2, 3] i * m) 6 = ds i),
              expChar (-(5 * (m : ℝ)) / 6)) =
          ∑ ds ∈ S, ∑ m ∈ Finset.Icc (1 : ℤ) 6,
            if ds = F m then coef ds * expChar (-(5 * (m : ℝ)) / 6) else 0 := by
      refine Finset.sum_congr rfl fun ds _ ↦ ?_
      rw [Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      by_cases hm : ds = F m
      · have hall : ∀ i, Int.gcd (![2, 3] i * m) 6 = ds i := fun i ↦ (congrFun hm i).symm
        rw [ite_eq_left hall, ite_eq_left hm]
      · have hne : ¬ ∀ i, Int.gcd (![2, 3] i * m) 6 = ds i := fun hall ↦ hm (funext hall).symm
        rw [ite_eq_right hne, ite_eq_right hm, mul_zero]
    rw [hrewrite, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Finset.sum_ite_eq']
  have hIcc : Finset.Icc (1 : ℤ) 6 = {1, 2, 3, 4, 5, 6} := by decide
  have hm1 : F 1 ∉ S := fun h ↦
    absurd (Finset.mem_filter.mp (Fintype.mem_piFinset.mp h 0)).2 (by decide)
  have hm2 : F 2 ∉ S := fun h ↦
    absurd (Finset.mem_filter.mp (Fintype.mem_piFinset.mp h 0)).2 (by decide)
  have hm4 : F 4 ∉ S := fun h ↦
    absurd (Finset.mem_filter.mp (Fintype.mem_piFinset.mp h 0)).2 (by decide)
  have hm5 : F 5 ∉ S := fun h ↦
    absurd (Finset.mem_filter.mp (Fintype.mem_piFinset.mp h 0)).2 (by decide)
  have hm3 : F 3 ∈ S := Fintype.mem_piFinset.mpr fun i ↦ by fin_cases i <;> decide
  have hm6 : F 6 ∈ S := Fintype.mem_piFinset.mpr fun i ↦ by fin_cases i <;> decide
  have hc3 : coef (F 3) = 63 := by
    simp only [coef, F, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [Nat.choose]
  have hc6 : coef (F 6) = 441 := by
    simp only [coef, F, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num [Nat.choose]
  have he3 : expChar (-(5 * ((3 : ℤ) : ℝ)) / 6) = -1 := by
    have harg : (2 : ℂ) * Real.pi * Complex.I * ((-(5 * ((3 : ℤ) : ℝ)) / 6 : ℝ) : ℂ) =
        Real.pi * Complex.I + ((-3 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [expChar_def, harg, Complex.exp_add, Complex.exp_pi_mul_I, Complex.exp_int_mul_two_pi_mul_I,
      mul_one]
  have he6 : expChar (-(5 * ((6 : ℤ) : ℝ)) / 6) = 1 := by
    have harg : -(5 * ((6 : ℤ) : ℝ)) / 6 = ((-5 : ℤ) : ℝ) := by norm_num
    rw [harg, expChar_intCast]
  change (blockOrderedSolutionCount 6 ![2, 2] ![2, 3] 5 : ℂ) =
    (1 / 6) * ∑ ds ∈ S, coef ds * _ at hthm
  rw [hswap, hIcc,
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton,
    ite_eq_right hm1, ite_eq_right hm2, ite_eq_left hm3,
    ite_eq_right hm4, ite_eq_right hm5, ite_eq_left hm6,
    hc3, hc6, he3, he6] at hthm
  have hval : (blockOrderedSolutionCount 6 ![2, 2] ![2, 3] 5 : ℂ) = ((63 : ℕ) : ℂ) := by
    rw [hthm]
    norm_num
  exact Nat.cast_injective hval

/-- **Modulo 4 illustration**: $M_4(2, 2, 1, 3, 1) = 24$, counting solutions to
$(x_1 + x_2) + 3(x_3 + x_4) \equiv 1 \pmod 4$ with $x_1 \ge x_2$ and $x_3 \ge x_4$. -/
theorem blockOrderedSolutionCount_benchmark_mod_four :
    blockOrderedSolutionCount 4 ![2, 2] ![1, 3] 1 = 24 := by
  have hthm := blockOrderedSolutionCount_of_common_gcd (by decide : 0 < 4) (by decide : 1 ≤ 2)
    ![2, 2] (as := ![1, 3]) (f := 1) (fun i ↦ by fin_cases i <;> decide) (one_dvd 1)
  have hfold : Finset.univ.fold Nat.gcd 0 ![2, 2] = 2 := by decide
  have hdiv : (Nat.gcd (4 / 1) (Finset.univ.fold Nat.gcd 0 ![2, 2])).divisors = {1, 2} := by
    rw [hfold]; decide
  have hc1 : (ZMod.intRamanujanSum 1 (1 / 1) : ℂ) = 1 := by simp
  have hc2 : (ZMod.intRamanujanSum 2 (1 / 1) : ℂ) = -1 := by
    rw [show (1 : ℤ) / 1 = 1 by decide]
    exact intRamanujanSum_two_one
  rw [hdiv, Finset.sum_pair (by decide)] at hthm
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one] at hthm
  rw [hc1, hc2] at hthm
  have hval : (blockOrderedSolutionCount 4 ![2, 2] ![1, 3] 1 : ℂ) = ((24 : ℕ) : ℂ) := by
    rw [hthm]
    norm_num [Nat.choose]
  exact Nat.cast_injective hval

end Papers.arxiv_2403_01923
