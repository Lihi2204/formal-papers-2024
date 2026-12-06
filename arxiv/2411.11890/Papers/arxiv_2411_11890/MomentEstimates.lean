module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arya Chandran, Vishnu Namboothiri K, "Some
   asymptotic formulae involving Cohen-Ramanujan expansions", arXiv:2411.11890,
   https://arxiv.org/abs/2411.11890. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.CohenRamanujan.Sums

import Papers.arxiv_2411_11890.Defs

/-!
# Moment and Cauchy–Schwarz Estimates for Cohen–Ramanujan Sums (`arXiv:2411.11890` Section 3)

This module proves the three bilinear moment and divisor-expansion bounds for products of
Cohen–Ramanujan sums in Section 3 of Chandran–Namboothiri (`arXiv:2411.11890`):

- Lemma 3.1: `sum_cohenRamanujanSum_mul_self_le` and its diagonal specializations
  `sum_norm_sq_cohenRamanujanSum_le` and `sum_norm_sq_cohenRamanujanSum_add_le`, bounding
  $\sum_{n \le N} c_r^s(n) c_k^s(n)$ by $N \tau_s(r^s) \tau_s(k^s) (r^s, k^s)_s$.
- Lemma 3.3: `norm_sum_cohenRamanujanSum_mul_shift_le_sqrt`, proving the
  Cauchy–Schwarz correlation bound
  $\bigl\|\sum_{n \le N} c_r^s(n) c_k^s(n + h)\bigr\| \le
  N^{1/2} (N + h)^{1/2} (r^s k^s)^{1/2} \tau_s(r^s) \tau_s(k^s)$.
- Lemma 3.5: `norm_sum_cohenRamanujanSum_mul_shift_le_two_mul`, proving the
  divisor-expansion bound $\bigl\|\sum_{n \le N} c_r^s(n) c_k^s(n + h)\bigr\| \le
  2 N \Phi_s(r^s) \tau(k)$ for $h \le N$.
-/

public section

namespace Papers.arxiv_2411_11890

open Filter Finset PaperLib
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma

/-! ### Lemma 3.1: Unshifted Bilinear Moment Bound -/

section Lemma31

private lemma sum_divisors_genGcd_pow_le {s r k : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) :
    (∑ d ∈ r.divisors, ∑ e ∈ k.divisors, Nat.genGcd s (d ^ s) (e ^ s)) ≤
      ArithmeticFunction.powDivisorCount s (r ^ s) *
        ArithmeticFunction.powDivisorCount s (k ^ s) *
        Nat.genGcd s (r ^ s) (k ^ s) := by
  have hg_pos : 0 < Nat.gcd r k := Nat.gcd_pos_of_pos_left k (by omega)
  have hstep1 :
      ∑ d ∈ r.divisors, ∑ e ∈ k.divisors, Nat.genGcd s (d ^ s) (e ^ s) =
        ∑ d ∈ r.divisors, ∑ e ∈ k.divisors,
          ∑ δ ∈ (Nat.gcd r k).divisors,
            if δ ∣ d ∧ δ ∣ e then ArithmeticFunction.kleeTotient s (δ ^ s) else 0 := by
    refine Finset.sum_congr rfl fun d hd ↦ Finset.sum_congr rfl fun e he ↦ ?_
    have hde_pos : 1 ≤ Nat.gcd d e := Nat.gcd_pos_of_pos_left e (Nat.pos_of_mem_divisors hd)
    rw [Nat.genGcd_pow_eq_pow_gcd hs, ← ArithmeticFunction.sum_divisors_kleeTotient_pow hs hde_pos,
      ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun δ _ ↦ rfl
    ext δ
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    refine ⟨fun ⟨hδg, _⟩ ↦ ⟨⟨⟨hδg.1.trans (Nat.dvd_of_mem_divisors hd),
      hδg.2.trans (Nat.dvd_of_mem_divisors he)⟩,
      Nat.gcd_ne_zero_left (Nat.mem_divisors.mp hd).2⟩, hδg⟩,
      fun ⟨⟨_, _⟩, hδg⟩ ↦ ⟨hδg, Nat.gcd_ne_zero_left (Nat.pos_of_mem_divisors hd).ne'⟩⟩
  have hswap :
      (∑ d ∈ r.divisors, ∑ e ∈ k.divisors,
        ∑ δ ∈ (Nat.gcd r k).divisors,
          if δ ∣ d ∧ δ ∣ e then ArithmeticFunction.kleeTotient s (δ ^ s) else 0) =
      ∑ δ ∈ (Nat.gcd r k).divisors,
        ArithmeticFunction.kleeTotient s (δ ^ s) *
          (r.divisors.filter (fun d ↦ δ ∣ d)).card *
          (k.divisors.filter (fun e ↦ δ ∣ e)).card := by
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun δ _ ↦ ?_
    have hinner : ∀ d ∈ r.divisors,
        (∑ e ∈ k.divisors,
          if δ ∣ d ∧ δ ∣ e then ArithmeticFunction.kleeTotient s (δ ^ s) else 0) =
          if δ ∣ d then
            ArithmeticFunction.kleeTotient s (δ ^ s) *
              (k.divisors.filter (fun e ↦ δ ∣ e)).card
          else 0 := by
      intro d _
      by_cases hδd : δ ∣ d
      · simp only [hδd, true_and, ↓reduceIte, ← Finset.sum_filter, Finset.sum_const,
          smul_eq_mul, mul_comm]
      · simp [hδd]
    rw [Finset.sum_comm, Finset.sum_congr rfl hinner, ← Finset.sum_filter, Finset.sum_const,
      smul_eq_mul]
    ring
  rw [hstep1, hswap, ArithmeticFunction.powDivisorCount_pow_eq_sigma_zero hs,
    ArithmeticFunction.powDivisorCount_pow_eq_sigma_zero hs, ArithmeticFunction.sigma_zero_apply,
    ArithmeticFunction.sigma_zero_apply, Nat.genGcd_pow_eq_pow_gcd hs,
    ← ArithmeticFunction.sum_divisors_kleeTotient_pow hs hg_pos, Finset.mul_sum]
  refine Finset.sum_le_sum fun δ _ ↦ ?_
  have hr_card : (r.divisors.filter (fun d ↦ δ ∣ d)).card ≤ r.divisors.card :=
    Finset.card_filter_le _ _
  have hk_card : (k.divisors.filter (fun e ↦ δ ∣ e)).card ≤ k.divisors.card :=
    Finset.card_filter_le _ _
  calc ArithmeticFunction.kleeTotient s (δ ^ s) *
          (r.divisors.filter (fun d ↦ δ ∣ d)).card *
          (k.divisors.filter (fun e ↦ δ ∣ e)).card
      ≤ ArithmeticFunction.kleeTotient s (δ ^ s) * r.divisors.card * k.divisors.card :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hr_card) hk_card
    _ = r.divisors.card * k.divisors.card * ArithmeticFunction.kleeTotient s (δ ^ s) := by
        ring

/-- **Lemma 3.1**: for $s, r, k \ge 1$ and $N \in \mathbb{N}$,
$\bigl\|\sum_{n=1}^N c_r^s(n)\,c_k^s(n)\bigr\| \le N\,\tau_s(r^s)\,\tau_s(k^s)\,(r^s, k^s)_s$. -/
theorem sum_cohenRamanujanSum_mul_self_le {s r k : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) (hk : 1 ≤ k)
    (N : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N,
      Complex.cohenRamanujanSum s r (n : ℤ) *
        Complex.cohenRamanujanSum s k (n : ℤ)‖ ≤
      (N : ℝ) * (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) *
        (Nat.genGcd s (r ^ s) (k ^ s) : ℝ) := by
  have hs0 : s ≠ 0 := by omega
  have hr0 : r ≠ 0 := by omega
  have hk0 : k ≠ 0 := by omega
  have hcast :
      (∑ n ∈ Finset.Icc 1 N,
        Complex.cohenRamanujanSum s r (n : ℤ) *
          Complex.cohenRamanujanSum s k (n : ℤ)) =
        ((∑ n ∈ Finset.Icc 1 N,
          Int.cohenRamanujanSum s r (n : ℤ) * Int.cohenRamanujanSum s k (n : ℤ) : ℤ) : ℂ) := by
    simp [Complex.cohenRamanujanSum_eq_int]
  rw [hcast, Complex.norm_intCast]
  have hexp :
      ∑ n ∈ Finset.Icc 1 N,
        Int.cohenRamanujanSum s r (n : ℤ) * Int.cohenRamanujanSum s k (n : ℤ) =
      ∑ d ∈ r.divisors, ∑ e ∈ k.divisors,
        ((N / Nat.lcm (d ^ s) (e ^ s) : ℕ) : ℤ) *
          (ArithmeticFunction.moebius (r / d) * ((d ^ s : ℕ) : ℤ) *
            (ArithmeticFunction.moebius (k / e) * ((e ^ s : ℕ) : ℤ))) := by
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        Int.cohenRamanujanSum s r (n : ℤ) * Int.cohenRamanujanSum s k (n : ℤ) =
          ∑ d ∈ r.divisors, ∑ e ∈ k.divisors,
            if ((d ^ s : ℕ) : ℤ) ∣ (n : ℤ) ∧ ((e ^ s : ℕ) : ℤ) ∣ (n : ℤ) then
              ArithmeticFunction.moebius (r / d) * ((d ^ s : ℕ) : ℤ) *
                (ArithmeticFunction.moebius (k / e) * ((e ^ s : ℕ) : ℤ))
            else 0 := by
      intro n _
      rw [Int.cohenRamanujanSum_def, Int.cohenRamanujanSum_def]
      simp only [show ¬(s = 0 ∨ r = 0) by omega, show ¬(s = 0 ∨ k = 0) by omega, ↓reduceIte,
        Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      by_cases hd_dvd : ((d ^ s : ℕ) : ℤ) ∣ (n : ℤ) <;>
        by_cases he_dvd : ((e ^ s : ℕ) : ℤ) ∣ (n : ℤ) <;>
        simp only [hd_dvd, he_dvd, and_self, and_false, false_and, ↓reduceIte, mul_zero, zero_mul]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    have hd1 : 1 ≤ d ^ s := Nat.one_le_iff_ne_zero.mpr
      (pow_ne_zero s (Nat.pos_of_mem_divisors hd).ne')
    have he1 : 1 ≤ e ^ s := Nat.one_le_iff_ne_zero.mpr
      (pow_ne_zero s (Nat.pos_of_mem_divisors he).ne')
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    congr 2
    have hfilt : (Finset.Icc 1 N).filter (fun n : ℕ ↦ ((d ^ s : ℕ) : ℤ) ∣ (n : ℤ) ∧
        ((e ^ s : ℕ) : ℤ) ∣ (n : ℤ)) =
        (Finset.Icc 1 N).filter (fun n : ℕ ↦ d ^ s ∣ n ∧ e ^ s ∣ n) := by
      ext (n : ℕ)
      simp only [Finset.mem_filter, Finset.mem_Icc, Int.ofNat_dvd]
    rw [hfilt, card_Icc_dvd_and_dvd_eq hd1 he1 N]
  rw [hexp]
  have habs_le :
      |((∑ d ∈ r.divisors, ∑ e ∈ k.divisors,
          ((N / Nat.lcm (d ^ s) (e ^ s) : ℕ) : ℤ) *
            (ArithmeticFunction.moebius (r / d) * ((d ^ s : ℕ) : ℤ) *
              (ArithmeticFunction.moebius (k / e) * ((e ^ s : ℕ) : ℤ))) : ℤ) : ℝ)| ≤
        (N : ℝ) * ((∑ d ∈ r.divisors, ∑ e ∈ k.divisors, Nat.genGcd s (d ^ s) (e ^ s) : ℕ) : ℝ) := by
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast]
    calc |∑ d ∈ r.divisors, ∑ e ∈ k.divisors,
            ((N / Nat.lcm (d ^ s) (e ^ s) : ℕ) : ℝ) *
              ((ArithmeticFunction.moebius (r / d) : ℝ) * ((d ^ s : ℕ) : ℝ) *
                ((ArithmeticFunction.moebius (k / e) : ℝ) * ((e ^ s : ℕ) : ℝ)))|
        ≤ ∑ d ∈ r.divisors, |∑ e ∈ k.divisors,
            ((N / Nat.lcm (d ^ s) (e ^ s) : ℕ) : ℝ) *
              ((ArithmeticFunction.moebius (r / d) : ℝ) * ((d ^ s : ℕ) : ℝ) *
                ((ArithmeticFunction.moebius (k / e) : ℝ) * ((e ^ s : ℕ) : ℝ)))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ r.divisors, ∑ e ∈ k.divisors,
            |((N / Nat.lcm (d ^ s) (e ^ s) : ℕ) : ℝ) *
              ((ArithmeticFunction.moebius (r / d) : ℝ) * ((d ^ s : ℕ) : ℝ) *
                ((ArithmeticFunction.moebius (k / e) : ℝ) * ((e ^ s : ℕ) : ℝ)))| :=
          Finset.sum_le_sum fun d _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ d ∈ r.divisors, ∑ e ∈ k.divisors,
            (N : ℝ) * (Nat.genGcd s (d ^ s) (e ^ s) : ℝ) := by
          refine Finset.sum_le_sum fun d hd ↦ Finset.sum_le_sum fun e he ↦ ?_
          set L := Nat.lcm (d ^ s) (e ^ s)
          have hL_pos : (0 : ℝ) < L := Nat.cast_pos.mpr
            (Nat.pos_of_ne_zero (Nat.lcm_ne_zero (pow_ne_zero s (Nat.pos_of_mem_divisors hd).ne')
              (pow_ne_zero s (Nat.pos_of_mem_divisors he).ne')))
          have hmu1 : |(ArithmeticFunction.moebius (r / d) : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := r / d)
          have hmu2 : |(ArithmeticFunction.moebius (k / e) : ℝ)| ≤ 1 := by
            exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k / e)
          have hdiv_le : ((N / L : ℕ) : ℝ) ≤ (N : ℝ) / (L : ℝ) := Nat.cast_div_le
          have hprod_eq : ((d ^ s : ℕ) : ℝ) * ((e ^ s : ℕ) : ℝ) =
              (Nat.genGcd s (d ^ s) (e ^ s) : ℝ) * (L : ℝ) := by
            exact_mod_cast (Nat.genGcd_pow_mul_lcm hs d e).symm
          have habs_term :
              |((N / L : ℕ) : ℝ) *
                ((ArithmeticFunction.moebius (r / d) : ℝ) * ((d ^ s : ℕ) : ℝ) *
                  ((ArithmeticFunction.moebius (k / e) : ℝ) * ((e ^ s : ℕ) : ℝ)))| =
                ((N / L : ℕ) : ℝ) *
                  (|(ArithmeticFunction.moebius (r / d) : ℝ)| *
                    |(ArithmeticFunction.moebius (k / e) : ℝ)| *
                    (((d ^ s : ℕ) : ℝ) * ((e ^ s : ℕ) : ℝ))) := by
            rw [abs_mul, abs_mul, abs_mul, abs_mul,
              abs_of_nonneg (Nat.cast_nonneg (N / L)),
              abs_of_nonneg (Nat.cast_nonneg (d ^ s) : (0 : ℝ) ≤ ((d ^ s : ℕ) : ℝ)),
              abs_of_nonneg (Nat.cast_nonneg (e ^ s) : (0 : ℝ) ≤ ((e ^ s : ℕ) : ℝ))]
            ring
          rw [habs_term]
          have hmu_prod : |(ArithmeticFunction.moebius (r / d) : ℝ)| *
              |(ArithmeticFunction.moebius (k / e) : ℝ)| ≤ 1 := by
            nlinarith [abs_nonneg (ArithmeticFunction.moebius (r / d) : ℝ),
              abs_nonneg (ArithmeticFunction.moebius (k / e) : ℝ)]
          calc ((N / L : ℕ) : ℝ) *
                  (|(ArithmeticFunction.moebius (r / d) : ℝ)| *
                    |(ArithmeticFunction.moebius (k / e) : ℝ)| *
                    (((d ^ s : ℕ) : ℝ) * ((e ^ s : ℕ) : ℝ)))
              ≤ ((N / L : ℕ) : ℝ) * (1 * (((d ^ s : ℕ) : ℝ) * ((e ^ s : ℕ) : ℝ))) := by
                gcongr
            _ ≤ ((N : ℝ) / (L : ℝ)) * (((d ^ s : ℕ) : ℝ) * ((e ^ s : ℕ) : ℝ)) := by
                rw [one_mul]
                exact mul_le_mul_of_nonneg_right hdiv_le (by positivity)
            _ = (N : ℝ) * (Nat.genGcd s (d ^ s) (e ^ s) : ℝ) := by
                rw [hprod_eq]
                field_simp [hL_pos.ne']
      _ = (N : ℝ) *
            ((∑ d ∈ r.divisors, ∑ e ∈ k.divisors, Nat.genGcd s (d ^ s) (e ^ s) : ℕ) : ℝ) := by
          simp [Finset.mul_sum]
  have hboundR :
      ((∑ d ∈ r.divisors, ∑ e ∈ k.divisors, Nat.genGcd s (d ^ s) (e ^ s) : ℕ) : ℝ) ≤
        (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) *
          (Nat.genGcd s (r ^ s) (k ^ s) : ℝ) := by
    exact_mod_cast sum_divisors_genGcd_pow_le hs hr
  calc |((∑ d ∈ r.divisors, ∑ e ∈ k.divisors,
          ((N / Nat.lcm (d ^ s) (e ^ s) : ℕ) : ℤ) *
            (ArithmeticFunction.moebius (r / d) * ((d ^ s : ℕ) : ℤ) *
              (ArithmeticFunction.moebius (k / e) * ((e ^ s : ℕ) : ℤ))) : ℤ) : ℝ)|
      ≤ (N : ℝ) * ((∑ d ∈ r.divisors, ∑ e ∈ k.divisors, Nat.genGcd s (d ^ s) (e ^ s) : ℕ) : ℝ) :=
        habs_le
    _ ≤ (N : ℝ) * ((ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) *
          (Nat.genGcd s (r ^ s) (k ^ s) : ℝ)) :=
        mul_le_mul_of_nonneg_left hboundR (Nat.cast_nonneg N)
    _ = (N : ℝ) * (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) *
          (Nat.genGcd s (r ^ s) (k ^ s) : ℝ) := by ring

/-- Diagonal specialization of Lemma 3.1:
$\sum_{n=1}^N |c_r^s(n)|^2 \le N\,r^s\,\tau_s(r^s)^2$. -/
theorem sum_norm_sq_cohenRamanujanSum_le {s r : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ‖Complex.cohenRamanujanSum s r (n : ℤ)‖ ^ 2 ≤
      (N : ℝ) * ((r ^ s : ℕ) : ℝ) *
        ((ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) ^ 2) := by
  have hreal : ∀ n : ℕ,
      ((‖Complex.cohenRamanujanSum s r (n : ℤ)‖ ^ 2 : ℝ) : ℂ) =
        Complex.cohenRamanujanSum s r (n : ℤ) *
          Complex.cohenRamanujanSum s r (n : ℤ) := by
    intro n
    rw [Complex.ofReal_pow, ← Complex.conj_mul', Complex.conj_cohenRamanujanSum]
  have hsum_eq :
      ((∑ n ∈ Finset.Icc 1 N, ‖Complex.cohenRamanujanSum s r (n : ℤ)‖ ^ 2 : ℝ) : ℂ) =
        ∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s r (n : ℤ) *
            Complex.cohenRamanujanSum s r (n : ℤ) := by
    rw [Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun n _ ↦ hreal n
  have hnorm_eq :
      ∑ n ∈ Finset.Icc 1 N, ‖Complex.cohenRamanujanSum s r (n : ℤ)‖ ^ 2 =
        ‖∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s r (n : ℤ) *
            Complex.cohenRamanujanSum s r (n : ℤ)‖ := by
    rw [← hsum_eq, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  rw [hnorm_eq]
  have hlem := sum_cohenRamanujanSum_mul_self_le hs hr hr N
  have hgcd : Nat.genGcd s (r ^ s) (r ^ s) = r ^ s := by
    rw [Nat.genGcd_pow_eq_pow_gcd hs, Nat.gcd_self]
  rw [hgcd] at hlem
  linarith [show (N : ℝ) * (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
      (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) * ((r ^ s : ℕ) : ℝ) =
      (N : ℝ) * ((r ^ s : ℕ) : ℝ) *
        ((ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) ^ 2) by ring]

/-- Shifted diagonal specialization of Lemma 3.1:
$\sum_{n=1}^N |c_k^s(n + h)|^2 \le (N + h)\,k^s\,\tau_s(k^s)^2$ for $h \in \mathbb{N}$. -/
theorem sum_norm_sq_cohenRamanujanSum_add_le {s k : ℕ} (hs : 1 ≤ s) (hk : 1 ≤ k) (N h : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, ‖Complex.cohenRamanujanSum s k ((n + h : ℕ) : ℤ)‖ ^ 2 ≤
      ((N + h : ℕ) : ℝ) * ((k ^ s : ℕ) : ℝ) *
        ((ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) ^ 2) := by
  have himg :
      ∑ n ∈ Finset.Icc 1 N, ‖Complex.cohenRamanujanSum s k ((n + h : ℕ) : ℤ)‖ ^ 2 =
        ∑ m ∈ (Finset.Icc 1 N).image (· + h),
          ‖Complex.cohenRamanujanSum s k (m : ℤ)‖ ^ 2 := by
    rw [Finset.sum_image (fun _ _ _ _ heq ↦ by omega)]
  have hsub :
      ∑ m ∈ (Finset.Icc 1 N).image (· + h),
        ‖Complex.cohenRamanujanSum s k (m : ℤ)‖ ^ 2 ≤
      ∑ m ∈ Finset.Icc 1 (N + h), ‖Complex.cohenRamanujanSum s k (m : ℤ)‖ ^ 2 := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ sq_nonneg _)
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨n, hn, rfl⟩
    rw [Finset.mem_Icc] at hn ⊢
    omega
  exact (himg ▸ hsub).trans (sum_norm_sq_cohenRamanujanSum_le hs hk (N + h))

end Lemma31

/-! ### Lemma 3.3: Cauchy–Schwarz Shifted Correlation Bound -/

section Lemma33

/-- **Lemma 3.3**: for $s, r, k \ge 1$ and $N, h \in \mathbb{N}$,
$\bigl\|\sum_{n=1}^N c_r^s(n)\,c_k^s(n + h)\bigr\| \le
N^{1/2} (N + h)^{1/2} (r^s k^s)^{1/2} \tau_s(r^s) \tau_s(k^s)$. -/
theorem norm_sum_cohenRamanujanSum_mul_shift_le_sqrt {s r k : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hk : 1 ≤ k) (N h : ℕ) :
    ‖∑ n ∈ Finset.Icc 1 N,
      Complex.cohenRamanujanSum s r (n : ℤ) *
        Complex.cohenRamanujanSum s k ((n + h : ℕ) : ℤ)‖ ≤
      (N : ℝ) ^ ((1 : ℝ) / 2) * ((N + h : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
        ((r ^ s * k ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
        (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) := by
  have hcs :
      (∑ n ∈ Finset.Icc 1 N,
          ‖Complex.cohenRamanujanSum s r (n : ℤ)‖ *
            ‖Complex.cohenRamanujanSum s k ((n + h : ℕ) : ℤ)‖) ^ 2 ≤
        (∑ n ∈ Finset.Icc 1 N, ‖Complex.cohenRamanujanSum s r (n : ℤ)‖ ^ 2) *
          (∑ n ∈ Finset.Icc 1 N,
            ‖Complex.cohenRamanujanSum s k ((n + h : ℕ) : ℤ)‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have h1 := sum_norm_sq_cohenRamanujanSum_le hs hr N
  have h2 := sum_norm_sq_cohenRamanujanSum_add_le hs hk N h
  have hsq_bound :
      (∑ n ∈ Finset.Icc 1 N,
          ‖Complex.cohenRamanujanSum s r (n : ℤ)‖ *
            ‖Complex.cohenRamanujanSum s k ((n + h : ℕ) : ℤ)‖) ^ 2 ≤
        ((N : ℝ) ^ ((1 : ℝ) / 2) * ((N + h : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
          ((r ^ s * k ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
          (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ)) ^ 2 := by
    have hprod :
        ((N : ℝ) * ((r ^ s : ℕ) : ℝ) *
            ((ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) ^ 2)) *
          (((N + h : ℕ) : ℝ) * ((k ^ s : ℕ) : ℝ) *
            ((ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) ^ 2)) =
          ((N : ℝ) ^ ((1 : ℝ) / 2) * ((N + h : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
            ((r ^ s * k ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
            (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
            (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ)) ^ 2 := by
      have hN_sq : ((N : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = (N : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
        norm_num
      have hNh_sq : (((N + h : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 = ((N + h : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg (N + h))]
        norm_num
      have hrk_sq : (((r ^ s * k ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 =
          ((r ^ s : ℕ) : ℝ) * ((k ^ s : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg (r ^ s * k ^ s))]
        norm_num
      calc ((N : ℝ) * ((r ^ s : ℕ) : ℝ) *
              ((ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) ^ 2)) *
            (((N + h : ℕ) : ℝ) * ((k ^ s : ℕ) : ℝ) *
              ((ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) ^ 2))
          = ((N : ℝ) * ((N + h : ℕ) : ℝ) * (((r ^ s : ℕ) : ℝ) * ((k ^ s : ℕ) : ℝ))) *
              ((ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) ^ 2) *
              ((ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) ^ 2) := by ring
        _ = (((N : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 * (((N + h : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) ^ 2 *
              (((r ^ s * k ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2)) ^ 2) *
              ((ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) ^ 2) *
              ((ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) ^ 2) := by
            rw [hN_sq, hNh_sq, hrk_sq]
        _ = ((N : ℝ) ^ ((1 : ℝ) / 2) * ((N + h : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
              ((r ^ s * k ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
              (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
              (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ)) ^ 2 := by ring
    calc (∑ n ∈ Finset.Icc 1 N,
            ‖Complex.cohenRamanujanSum s r (n : ℤ)‖ *
              ‖Complex.cohenRamanujanSum s k ((n + h : ℕ) : ℤ)‖) ^ 2
        ≤ (∑ n ∈ Finset.Icc 1 N, ‖Complex.cohenRamanujanSum s r (n : ℤ)‖ ^ 2) *
            (∑ n ∈ Finset.Icc 1 N,
              ‖Complex.cohenRamanujanSum s k ((n + h : ℕ) : ℤ)‖ ^ 2) := hcs
      _ ≤ ((N : ℝ) * ((r ^ s : ℕ) : ℝ) *
            ((ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) ^ 2)) *
          (((N + h : ℕ) : ℝ) * ((k ^ s : ℕ) : ℝ) *
            ((ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) ^ 2)) :=
          mul_le_mul h1 h2 (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = ((N : ℝ) ^ ((1 : ℝ) / 2) * ((N + h : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
            ((r ^ s * k ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
            (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
            (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ)) ^ 2 := hprod
  have hsum_le :
      ∑ n ∈ Finset.Icc 1 N,
        ‖Complex.cohenRamanujanSum s r (n : ℤ)‖ *
          ‖Complex.cohenRamanujanSum s k ((n + h : ℕ) : ℤ)‖ ≤
        (N : ℝ) ^ ((1 : ℝ) / 2) * ((N + h : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
          ((r ^ s * k ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
          (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) := by
    nlinarith [Finset.sum_nonneg (s := Finset.Icc 1 N) (fun n _ ↦
        mul_nonneg (norm_nonneg (Complex.cohenRamanujanSum s r (n : ℤ)))
          (norm_nonneg (Complex.cohenRamanujanSum s k ((n + h : ℕ) : ℤ)))),
      show (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * ((N + h : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
        ((r ^ s * k ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
        (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
        (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) by positivity]
  calc ‖∑ n ∈ Finset.Icc 1 N,
          Complex.cohenRamanujanSum s r (n : ℤ) *
            Complex.cohenRamanujanSum s k ((n + h : ℕ) : ℤ)‖
      ≤ ∑ n ∈ Finset.Icc 1 N,
          ‖Complex.cohenRamanujanSum s r (n : ℤ) *
            Complex.cohenRamanujanSum s k ((n + h : ℕ) : ℤ)‖ := norm_sum_le _ _
    _ = ∑ n ∈ Finset.Icc 1 N,
          ‖Complex.cohenRamanujanSum s r (n : ℤ)‖ *
            ‖Complex.cohenRamanujanSum s k ((n + h : ℕ) : ℤ)‖ := by
        simp
    _ ≤ (N : ℝ) ^ ((1 : ℝ) / 2) * ((N + h : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
          ((r ^ s * k ^ s : ℕ) : ℝ) ^ ((1 : ℝ) / 2) *
          (ArithmeticFunction.powDivisorCount s (r ^ s) : ℝ) *
          (ArithmeticFunction.powDivisorCount s (k ^ s) : ℝ) := hsum_le

end Lemma33

/-! ### Lemma 3.5: Divisor-Expansion Shift Bound -/

section Lemma35

/-- **Lemma 3.5**: for $s, r, k \ge 1$ and $h \le N$,
$\bigl\|\sum_{n=1}^N c_r^s(n)\,c_k^s(n + h)\bigr\| \le 2 N\,\Phi_s(r^s)\,\tau(k)$. -/
theorem norm_sum_cohenRamanujanSum_mul_shift_le_two_mul {s r k N h : ℕ} (hs : 1 ≤ s) (hr : 1 ≤ r)
    (hk : 1 ≤ k) (hhN : h ≤ N) :
    ‖∑ n ∈ Finset.Icc 1 N,
      Complex.cohenRamanujanSum s r (n : ℤ) *
        Complex.cohenRamanujanSum s k ((n + h : ℕ) : ℤ)‖ ≤
      2 * (N : ℝ) * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) *
        (ArithmeticFunction.sigma 0 k : ℝ) := by
  have hrewrite :
      ∑ n ∈ Finset.Icc 1 N,
        Complex.cohenRamanujanSum s r (n : ℤ) *
          Complex.cohenRamanujanSum s k ((n + h : ℕ) : ℤ) =
      ∑ d ∈ k.divisors,
        (ArithmeticFunction.moebius (k / d) : ℂ) * ((d ^ s : ℕ) : ℂ) *
          ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h),
            Complex.cohenRamanujanSum s r (n : ℤ) := by
    have hterm : ∀ n ∈ Finset.Icc 1 N,
        Complex.cohenRamanujanSum s r (n : ℤ) *
          Complex.cohenRamanujanSum s k ((n + h : ℕ) : ℤ) =
        ∑ d ∈ k.divisors,
          if d ^ s ∣ n + h then
            (ArithmeticFunction.moebius (k / d) : ℂ) * ((d ^ s : ℕ) : ℂ) *
              Complex.cohenRamanujanSum s r (n : ℤ)
          else 0 := by
      intro n _
      rw [Complex.cohenRamanujanSum_eq_int s k ((n + h : ℕ) : ℤ),
        Int.cohenRamanujanSum_def]
      simp only [show ¬(s = 0 ∨ k = 0) by omega, ↓reduceIte, Int.cast_sum, Finset.sum_filter,
        Finset.mul_sum, Int.natCast_dvd_natCast]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      split_ifs <;> simp [mul_comm, mul_left_comm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← Finset.sum_filter, Finset.mul_sum]
  rw [hrewrite]
  have hterm_le : ∀ d ∈ k.divisors,
      ‖(ArithmeticFunction.moebius (k / d) : ℂ) * ((d ^ s : ℕ) : ℂ) *
        ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h),
          Complex.cohenRamanujanSum s r (n : ℤ)‖ ≤
        ((N + h : ℕ) : ℝ) * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) := by
    intro d hd
    have hd1 : 1 ≤ d ^ s := Nat.one_le_iff_ne_zero.mpr
      (pow_ne_zero s (Nat.pos_of_mem_divisors hd).ne')
    have hds_pos : (0 : ℝ) < ((d ^ s : ℕ) : ℝ) := Nat.cast_pos.mpr hd1
    have hmu : ‖(ArithmeticFunction.moebius (k / d) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_intCast]
      exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := k / d)
    have hinner :
        ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h),
          Complex.cohenRamanujanSum s r (n : ℤ)‖ ≤
          ((((Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h)).card : ℕ) : ℝ) *
            (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) := by
      calc ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h),
              Complex.cohenRamanujanSum s r (n : ℤ)‖
          ≤ ∑ _n ∈ (Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h),
              (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦
              Complex.norm_cohenRamanujanSum_le_kleeTotient s r (n : ℤ))
        _ = ((((Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h)).card : ℕ) : ℝ) *
              (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
    have hcard_le :
        ((((Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h)).card : ℕ) : ℝ) ≤
          ((N + h : ℕ) : ℝ) / ((d ^ s : ℕ) : ℝ) := by
      have hcardN : ((Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h)).card ≤
          (N + h) / (d ^ s) := by
        have h1 := card_Icc_dvd_and_dvd_add_le hd1 le_rfl N h
        simpa [Nat.lcm_one_right] using h1
      exact (Nat.cast_le.mpr hcardN).trans Nat.cast_div_le
    rw [norm_mul, norm_mul, Complex.norm_natCast]
    calc ‖(ArithmeticFunction.moebius (k / d) : ℂ)‖ * ((d ^ s : ℕ) : ℝ) *
            ‖∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h),
              Complex.cohenRamanujanSum s r (n : ℤ)‖
        ≤ 1 * ((d ^ s : ℕ) : ℝ) *
            ((((Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h)).card : ℕ) : ℝ) *
              (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) := by
          rw [mul_assoc (1 * ((d ^ s : ℕ) : ℝ))]
          exact mul_le_mul (mul_le_mul_of_nonneg_right hmu hds_pos.le) hinner
            (norm_nonneg _) (by positivity)
      _ ≤ ((d ^ s : ℕ) : ℝ) * (((N + h : ℕ) : ℝ) / ((d ^ s : ℕ) : ℝ)) *
            (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) := by
          rw [one_mul]
          gcongr
      _ = ((N + h : ℕ) : ℝ) * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) := by
          field_simp [hds_pos.ne']
  calc ‖∑ d ∈ k.divisors,
          (ArithmeticFunction.moebius (k / d) : ℂ) * ((d ^ s : ℕ) : ℂ) *
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h),
              Complex.cohenRamanujanSum s r (n : ℤ)‖
      ≤ ∑ d ∈ k.divisors,
          ‖(ArithmeticFunction.moebius (k / d) : ℂ) * ((d ^ s : ℕ) : ℂ) *
            ∑ n ∈ (Finset.Icc 1 N).filter (fun n ↦ d ^ s ∣ n + h),
              Complex.cohenRamanujanSum s r (n : ℤ)‖ := norm_sum_le _ _
    _ ≤ ∑ _d ∈ k.divisors,
          ((N + h : ℕ) : ℝ) * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) :=
        Finset.sum_le_sum hterm_le
    _ = ((N + h : ℕ) : ℝ) * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) *
          (ArithmeticFunction.sigma 0 k : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, ArithmeticFunction.sigma_zero_apply]
        ring
    _ ≤ 2 * (N : ℝ) * (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) *
          (ArithmeticFunction.sigma 0 k : ℝ) := by
        have hNh : ((N + h : ℕ) : ℝ) ≤ 2 * (N : ℝ) := by
          exact_mod_cast (by omega : N + h ≤ 2 * N)
        have hphi_pos : (0 : ℝ) < (ArithmeticFunction.kleeTotient s (r ^ s) : ℝ) :=
          Nat.cast_pos.mpr (ArithmeticFunction.kleeTotient_pos hs (Nat.one_le_pow s r hr))
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hNh hphi_pos.le) (Nat.cast_nonneg _)

end Lemma35

end Papers.arxiv_2411_11890
