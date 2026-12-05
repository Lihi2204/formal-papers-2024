module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Rogelio Tomás García,
"Farey fractions with equal numerators and the rank of unit fractions",
arXiv:2404.08283 (v1), https://arxiv.org/abs/2404.08283v1. Original paper
copyright (c) 2024 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2404_08283/README.md. -/

public import Papers.arxiv_2404_08283.EqualNumerators

/-!
# Rank of Fractions of the Form $2 / k$ in Positive Farey Sequences

This module formalizes analytical formulas and shift-periodicity identities for equal-numerator
counts $\mathcal{N}_n^{2 / k}(h)$ and Farey ranks $I_n(2 / k)$ of odd-denominator fractions
$2 / k$ in the positive Farey sequence $F_n = \mathcal{F}(n) \setminus \{0\}$:

- **Truncated equal-numerator counts below $2 / k$**: proves the midpoint formula for
  $\mathcal{N}_n^{2 / (2 k - 1)}(h)$ when $k > 1$, $h > 2$, and $(2 k - 1) h \le 2 n$
  (`Rat.cast_fareyLtNumCount_two_div_two_mul_sub_one`), the odd-$k$ formula for
  $\mathcal{N}_n^{2 / k}(h)$ when $2 < h < n$, $k > 1$, and $k < 2 n / h - 1$
  (`Rat.cast_fareyLtNumCount_two_div`), and the sharp all-$h$ formula with boundary terms
  $+\frac{1}{2}\delta_{1, h} - \frac{1}{2}\delta_{2, h}$ for all $h > 0$, odd $k > 1$, and
  $h k \le 2 n$ (`Rat.cast_fareyLtNumCount_two_div_of_mul_le`), accompanied by explicit $F_5$
  counterexamples at the boundary values $h = 1$, $h = 2$, and $k = 1$.
- **Analytical formula and $\mathrm{lcm}$-periodicity for $I_n(2 / k)$**: proves the closed-form
  Möbius--totient expression for $I_n(2 / k)$ when $k$ is odd with $2 < k \le n$
  (`Rat.cast_fareyRank_two_div`) and the shift identity relating $I_{n'}(2 / k')$ to $I_n(2 / k)$
  along $k' = k + p\,\mathrm{lcm}(1, \dots, c)$ for even $c > 1$
  (`Rat.cast_fareyRank_two_div_add_lcm`).
- **Joint intended-domain witness**: verifies simultaneous non-vacuity and explicit positive counts
  at $(n, h, k, c, p) = (12, 5, 3, 4, 1)$ (`Rat.exists_intended_domain_farey_two_div_witness`).

## Main declarations

- `Rat.cast_fareyLtNumCount_two_div_two_mul_sub_one`
- `Rat.cast_fareyLtNumCount_two_div`
- `Rat.cast_fareyLtNumCount_two_div_of_mul_le`
- `Rat.counterexample_fareyLtNumCount_two_div_h_one`,
  `Rat.counterexample_fareyLtNumCount_two_div_h_two`,
  `Rat.counterexample_fareyLtNumCount_two_div_k_one`
- `Rat.cast_fareyRank_two_div`, `Rat.cast_fareyRank_two_div_add_lcm`
- `Rat.exists_intended_domain_farey_two_div_witness`

## Source correspondence

- `main.tex` (`arXiv:2404.08283v1`, Section 4, `\label{sec3}`,
  lines 329–362):
  - `\label{corN2k}` and its proof via `\label{lema1}` and `\label{N_n(h)}` (lines 330–345):
    `Rat.cast_fareyLtNumCount_two_div_two_mul_sub_one`, `Rat.cast_fareyLtNumCount_two_div`,
    `Rat.cast_fareyLtNumCount_two_div_of_mul_le`,
    `Rat.counterexample_fareyLtNumCount_two_div_h_one`,
    `Rat.counterexample_fareyLtNumCount_two_div_h_two`,
    `Rat.counterexample_fareyLtNumCount_two_div_k_one`.
  - Unlabelled rank and periodicity corollary for $I_n(2 / k)$ (lines 347–361):
    `Rat.cast_fareyRank_two_div`, `Rat.cast_fareyRank_two_div_add_lcm`.
  - Concrete joint non-vacuity witness across the standing inequalities:
    `Rat.exists_intended_domain_farey_two_div_witness`.

## Formalization notes

- **Boundary hypotheses at $h \in \{1, 2\}$ and $k = 1$ in Corollary 4.1
  (`arXiv:2404.08283v1`, Section 4, lines 330–345)**: The proof derives the expression for
  $\mathcal{N}_n^{2 / (2 k - 1)}(h)$ from the midpoint count $\varphi(h) / 2$ of Lemma 2.1
  (which assumes $k > 1$ and $h > 2$) and Theorem 2.2, whereas the corollary header relaxes
  these bounds to $0 < h < n$ and $0 < k < 2 n / h - 1$ with $k$ odd. On $F_5$, the unguarded
  displayed formula differs from $\mathcal{N}_n^{2 / k}(h)$ at $(n, h, k) = (5, 1, 3)$ ($4$ vs
  $7 / 2$, `Rat.counterexample_fareyLtNumCount_two_div_h_one`), at $(n, h, k) = (5, 2, 3)$ ($1$ vs
  $3 / 2$, `Rat.counterexample_fareyLtNumCount_two_div_h_two`), and at $(n, h, k) = (5, 3, 1)$
  ($2$ vs $3$, `Rat.counterexample_fareyLtNumCount_two_div_k_one`, where $2 / 1 > 1$ exceeds all
  elements of $F_5$). Retaining $2 < h$ and $1 < k$ yields the exact displayed formula
  (`Rat.cast_fareyLtNumCount_two_div`), while for all $h > 0$, odd $k > 1$, and $h k \le 2 n$ the
  sharp identity includes $+\frac{1}{2}\delta_{1, h} - \frac{1}{2}\delta_{2, h}$
  (`Rat.cast_fareyLtNumCount_two_div_of_mul_le`). When $2 < k \le n$, we have
  $\lfloor 2 n / k \rfloor \ge 2$, so the $+1 / 2$ contribution at $j = 1$ and the $-1 / 2$
  contribution at $j = 2$ cancel identically upon summation; consequently, both parts of the
  subsequent corollary for $I_n(2 / k)$ (`Rat.cast_fareyRank_two_div`,
  `Rat.cast_fareyRank_two_div_add_lcm`) hold exactly as stated.
-/

public section

namespace Papers.arxiv_2404_08283

namespace Rat

/-! ### Truncated Equal-Numerator Counts Below $2 / k$ -/

private lemma filter_ge_two_div_two_mul_sub_one_eq_max {h n k : ℕ} (hk : 1 ≤ k)
    (hkn : (2 * k - 1) * h ≤ 2 * n) :
    ((posFareyFinset n).filter fun r ↦
        2 / ((2 * k - 1 : ℕ) : ℚ) ≤ r ∧ r.num = (h : ℤ)) =
      (posFareyFinset (max n (k * h))).filter fun r ↦
        2 / ((2 * k - 1 : ℕ) : ℚ) ≤ r ∧ r.num = (h : ℤ) := by
  ext r
  simp only [Finset.mem_filter]
  refine ⟨fun ⟨hrF, hge, hnum⟩ ↦ ⟨posFareyFinset_mono (le_max_left n (k * h)) hrF, hge, hnum⟩,
    fun ⟨hrF, hge, hnum⟩ ↦ ⟨?_, hge, hnum⟩⟩
  rcases mem_posFareyFinset.mp hrF with ⟨hr01, _⟩
  have hr_eq : r = (h : ℚ) / (r.den : ℚ) := by
    rw [← Int.cast_natCast, ← hnum, r.num_div_den]
  have h2k_pos : (0 : ℚ) < ((2 * k - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℚ) < (r.den : ℚ) := Nat.cast_pos.mpr r.den_pos
  have hmulQ : 2 * (r.den : ℚ) ≤ (h : ℚ) * ((2 * k - 1 : ℕ) : ℚ) := by
    rw [hr_eq] at hge
    exact (div_le_div_iff₀ h2k_pos hden_pos).mp hge
  have hmulN : 2 * r.den ≤ h * (2 * k - 1) := by
    have hQ : ((2 * r.den : ℕ) : ℚ) ≤ ((h * (2 * k - 1) : ℕ) : ℚ) := by
      push_cast
      linarith
    exact Nat.cast_le.mp hQ
  have hden_le : r.den ≤ n := by
    have hcomm : h * (2 * k - 1) = (2 * k - 1) * h := mul_comm _ _
    omega
  exact mem_posFareyFinset.mpr ⟨hr01, hden_le⟩

private lemma cast_fareyLtNumCount_two_div_two_mul_sub_one_eq_sub {h n k : ℕ} (hk : 1 < k)
    (hh : 2 < h) (hkn : (2 * k - 1) * h ≤ 2 * n) :
    (fareyLtNumCount n (2 / ((2 * k - 1 : ℕ) : ℚ)) h : ℚ) =
      (fareyNumCount n h : ℚ) - ((k : ℚ) - 3 / 2) * (h.totient : ℚ) := by
  have hxy : (2 / ((2 * k - 1 : ℕ) : ℚ)) ≤ 1 / ((k - 1 : ℕ) : ℚ) := by
    have hk1_pos : (0 : ℚ) < ((k - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    have h2k_pos : (0 : ℚ) < ((2 * k - 1 : ℕ) : ℚ) := Nat.cast_pos.mpr (by omega)
    rw [div_le_div_iff₀ h2k_pos hk1_pos]
    have hQ : ((2 * (k - 1) : ℕ) : ℚ) ≤ ((2 * k - 1 : ℕ) : ℚ) :=
      Nat.cast_le.mpr (by omega)
    push_cast at hQ
    linarith
  have hkh_N : k * h - 1 ≤ max n (k * h) :=
    le_trans (Nat.sub_le (k * h) 1) (le_max_right n (k * h))
  have hmul_N : h * (k - 1) ≤ max n (k * h) := by
    have hle : h * (k - 1) ≤ k * h := by
      calc
        h * (k - 1) ≤ h * k := Nat.mul_le_mul_left h (Nat.sub_le k 1)
        _ = k * h := mul_comm h k
    exact le_trans hle (le_max_right n (k * h))
  have hIco_N := congrArg (Nat.cast : ℕ → ℚ)
    (fareyLtNumCount_add_card_Ico (n := max n (k * h)) hxy h)
  rw [Nat.cast_add,
    cast_card_posFareyFinset_Ico_two_div_unit_filter_num_eq hk hh hkh_N] at hIco_N
  have hy_N := congrArg (Int.cast : ℤ → ℚ)
    (intCast_fareyLtNumCount_one_div_eq_sub (by omega : 0 < h) (by omega : 0 < k - 1) hmul_N)
  have h1hZ : (if 1 = h then (1 : ℤ) else 0) = 0 := by simp [show 1 ≠ h by omega]
  rw [h1hZ] at hy_N
  simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_one, sub_zero] at hy_N
  rw [hy_N, Nat.cast_sub hk.le, Nat.cast_one] at hIco_N
  have hge_N := congrArg (Nat.cast : ℕ → ℚ)
    (fareyLtNumCount_add_card_ge (max n (k * h)) (2 / ((2 * k - 1 : ℕ) : ℚ)) h)
  rw [Nat.cast_add] at hge_N
  have hge_n := congrArg (Nat.cast : ℕ → ℚ)
    (fareyLtNumCount_add_card_ge n (2 / ((2 * k - 1 : ℕ) : ℚ)) h)
  rw [Nat.cast_add, filter_ge_two_div_two_mul_sub_one_eq_max hk.le hkn] at hge_n
  linarith

/-- Midpoint equal-numerator count formula over $\mathbb{Q}$: for integers $k > 1$, $h > 2$, and
$(2 k - 1) h \le 2 n$,
$\mathcal{N}_n^{2 / (2 k - 1)}(h) = n \frac{\varphi(h)}{h} - \bigl(k - \frac{1}{2}\bigr)\varphi(h) -
\sum_{d \mid h} \mu(d)\{n / d\}$. -/
theorem cast_fareyLtNumCount_two_div_two_mul_sub_one {h n k : ℕ} (hk : 1 < k) (hh : 2 < h)
    (hkn : (2 * k - 1) * h ≤ 2 * n) :
    (fareyLtNumCount n (2 / ((2 * k - 1 : ℕ) : ℚ)) h : ℚ) =
      (n : ℚ) * ((h.totient : ℚ) / (h : ℚ)) - ((k : ℚ) - 1 / 2) * (h.totient : ℚ) -
        ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / (d : ℚ)) := by
  have hh0 : 0 < h := by omega
  have hhn : h ≤ n := by
    have h3 : 3 * h ≤ (2 * k - 1) * h := Nat.mul_le_mul_right h (by omega)
    omega
  have h1h : (if 1 = h then (1 : ℚ) else 0) = 0 := by simp [show 1 ≠ h by omega]
  rw [cast_fareyLtNumCount_two_div_two_mul_sub_one_eq_sub hk hh hkn,
    cast_fareyNumCount_of_le hh0 hhn, h1h]
  ring

/-- Analytical formula for the equal-numerator count $\mathcal{N}_n^{2 / k}(h)$ over $\mathbb{Q}$
when $2 < h < n$, $k > 1$ is odd, and $k < 2 n / h - 1$:
$\mathcal{N}_n^{2 / k}(h) = n \frac{\varphi(h)}{h} - \frac{k}{2}\varphi(h) -
\sum_{d \mid h} \mu(d)\{n / d\}$. -/
theorem cast_fareyLtNumCount_two_div {h n k : ℕ} (hh : 2 < h) (hn : h < n) (hk : 1 < k)
    (hk_odd : Odd k) (hkn : (k : ℚ) < 2 * (n : ℚ) / (h : ℚ) - 1) :
    (fareyLtNumCount n (2 / (k : ℚ)) h : ℚ) =
      (n : ℚ) * ((h.totient : ℚ) / (h : ℚ)) - ((k : ℚ) / 2) * (h.totient : ℚ) -
        ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / (d : ℚ)) := by
  obtain ⟨m, rfl⟩ := hk_odd
  have hm1 : 1 < m + 1 := by omega
  have hk_sub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
  have hhQ : (0 : ℚ) < (h : ℚ) := Nat.cast_pos.mpr (by omega)
  have hmul_le : (2 * (m + 1) - 1) * h ≤ 2 * n := by
    have hlt_div : ((2 * m + 1 : ℕ) : ℚ) + 1 < 2 * (n : ℚ) / (h : ℚ) := by linarith
    have hmulQ : (((2 * m + 1 : ℕ) : ℚ) + 1) * (h : ℚ) < 2 * (n : ℚ) :=
      (lt_div_iff₀ hhQ).mp hlt_div
    push_cast at hmulQ
    have hleQ : (((2 * m + 1) * h : ℕ) : ℚ) ≤ ((2 * n : ℕ) : ℚ) := by
      push_cast
      nlinarith
    rw [hk_sub]
    exact Nat.cast_le.mp hleQ
  have h1h : (if 1 = h then (1 : ℚ) else 0) = 0 := by simp [show 1 ≠ h by omega]
  conv_lhs => rw [← hk_sub]
  rw [cast_fareyLtNumCount_two_div_two_mul_sub_one_eq_sub hm1 hh hmul_le,
    cast_fareyNumCount (by omega : 0 < h) hn, h1h]
  push_cast
  ring

private lemma fareyLtNumCount_two_div_eq_card_coprime_Ioc {h n k : ℕ} (hh : 0 < h) (hk : 1 < k) :
    fareyLtNumCount n (2 / (k : ℚ)) h =
      ((Finset.Ioc ((h * k) / 2) n).filter (h.Coprime ·)).card := by
  have hkQ : (0 : ℚ) < (k : ℚ) := Nat.cast_pos.mpr (by omega)
  have hle1 : 2 / (k : ℚ) ≤ 1 := by
    rw [div_le_one hkQ]
    exact_mod_cast (by omega : 2 ≤ k)
  rw [fareyLtNumCount_eq_card_coprime_filter hh hle1]
  congr 1
  ext m
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hm1, hmn⟩, hcop, hlt⟩
    have hmQ : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm1
    have hmulQ : (h : ℚ) * (k : ℚ) < 2 * (m : ℚ) := by
      linarith [(div_lt_div_iff₀ hmQ hkQ).mp hlt]
    have hmulN : h * k < 2 * m := by
      have hQ : ((h * k : ℕ) : ℚ) < ((2 * m : ℕ) : ℚ) := by push_cast; linarith
      exact Nat.cast_lt.mp hQ
    exact ⟨⟨by omega, hmn⟩, hcop⟩
  · rintro ⟨⟨hdiv_lt, hmn⟩, hcop⟩
    have hm1 : 1 ≤ m := by omega
    have hmQ : (0 : ℚ) < (m : ℚ) := Nat.cast_pos.mpr hm1
    have hmulN : h * k < 2 * m := by omega
    have hmulQ : (h : ℚ) * (k : ℚ) < 2 * (m : ℚ) := by
      have hQ : ((h * k : ℕ) : ℚ) < ((2 * m : ℕ) : ℚ) := Nat.cast_lt.mpr hmulN
      push_cast at hQ
      exact hQ
    refine ⟨⟨hm1, hmn⟩, hcop, ?_⟩
    rw [div_lt_div_iff₀ hmQ hkQ]
    linarith

/-- Sharp all-$h$ analytical formula for $\mathcal{N}_n^{2 / k}(h)$ over $\mathbb{Q}$ when $h > 0$,
$k > 1$ is odd, and $h k \le 2 n$:
$\mathcal{N}_n^{2 / k}(h) = n \frac{\varphi(h)}{h} - \frac{k}{2}\varphi(h) -
\sum_{d \mid h} \mu(d)\{n / d\} + \frac{1}{2}\delta_{1, h} - \frac{1}{2}\delta_{2, h}$. -/
theorem cast_fareyLtNumCount_two_div_of_mul_le {h n k : ℕ} (hh : 0 < h) (hk : 1 < k)
    (hk_odd : Odd k) (hkn : h * k ≤ 2 * n) :
    (fareyLtNumCount n (2 / (k : ℚ)) h : ℚ) =
      (n : ℚ) * ((h.totient : ℚ) / (h : ℚ)) - ((k : ℚ) / 2) * (h.totient : ℚ) -
        ∑ d ∈ h.divisors, (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / (d : ℚ)) +
        (if 1 = h then (1 / 2 : ℚ) else 0) - (if 2 = h then (1 / 2 : ℚ) else 0) := by
  rcases (by omega : h = 1 ∨ h = 2 ∨ 2 < h) with rfl | rfl | hh2
  · rw [fareyLtNumCount_two_div_eq_card_coprime_Ioc Nat.one_pos hk]
    have hfilt : (Finset.Ioc ((1 * k) / 2) n).filter (Nat.Coprime 1 ·) =
        Finset.Ioc (k / 2) n := by
      rw [one_mul]
      exact Finset.filter_eq_self.mpr fun m _ ↦ Nat.coprime_one_left m
    rw [hfilt, Nat.card_Ioc]
    obtain ⟨q, rfl⟩ := hk_odd
    have hdiv : (2 * q + 1) / 2 = q := by omega
    have hqn : q ≤ n := by omega
    have hdiv1 : (1 : ℕ).divisors = {1} := by decide
    have hnZ : (n : ℚ) / 1 = ((n : ℤ) : ℚ) := by simp
    rw [hdiv, Nat.cast_sub hqn, hdiv1, Finset.sum_singleton, Nat.totient_one, Nat.cast_one,
      hnZ, Int.fract_intCast]
    simp only [↓reduceIte, OfNat.ofNat_ne_one, mul_zero, div_one, mul_one, sub_zero]
    push_cast
    ring
  · have hZ := Nat.card_coprime_Ioc_eq_sum_divisors_moebius (by decide : 0 < 2)
      (by omega : (2 * k) / 2 ≤ n)
    rw [fareyLtNumCount_two_div_eq_card_coprime_Ioc (by decide : 0 < 2) hk]
    have hQ : ((((Finset.Ioc ((2 * k) / 2) n).filter (Nat.Coprime 2 ·)).card : ℕ) : ℚ) =
        (∑ d ∈ (2 : ℕ).divisors, (ArithmeticFunction.moebius d : ℚ) * ((n / d : ℕ) : ℚ)) -
          ∑ d ∈ (2 : ℕ).divisors, (ArithmeticFunction.moebius d : ℚ) * ((k / d : ℕ) : ℚ) := by
      have h2k : (2 * k) / 2 = k := by omega
      have hcast := congrArg (Int.cast : ℤ → ℚ) hZ
      rw [h2k] at hcast ⊢
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast, mul_sub,
        Finset.sum_sub_distrib] using hcast
    rw [hQ, Nat.sum_divisors_moebius_mul_natDiv_eq (by decide : 0 < 2) n]
    obtain ⟨q, rfl⟩ := hk_odd
    have hdiv2 : (2 : ℕ).divisors = {1, 2} := by decide
    have hq1 : (2 * q + 1) / 1 = 2 * q + 1 := by omega
    have hq2 : (2 * q + 1) / 2 = q := by omega
    have hmu2 : ArithmeticFunction.moebius 2 = -1 :=
      ArithmeticFunction.moebius_apply_prime Nat.prime_two
    rw [show (∑ d ∈ (2 : ℕ).divisors,
          (ArithmeticFunction.moebius d : ℚ) * (((2 * q + 1) / d : ℕ) : ℚ)) =
        (q : ℚ) + 1 by
      rw [hdiv2, Finset.sum_pair (by decide), hq1, hq2, ArithmeticFunction.moebius_apply_one,
        hmu2]
      push_cast
      ring]
    rw [Nat.totient_two]
    simp only [Nat.reduceEqDiff, ↓reduceIte]
    push_cast
    ring
  · obtain ⟨m, rfl⟩ := hk_odd
    have hm1 : 1 < m + 1 := by omega
    have hk_sub : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    have hmul_le : (2 * (m + 1) - 1) * h ≤ 2 * n := by
      rw [hk_sub, mul_comm]
      exact hkn
    have h1h : (if 1 = h then (1 / 2 : ℚ) else 0) = 0 := by simp [show 1 ≠ h by omega]
    have h2h : (if 2 = h then (1 / 2 : ℚ) else 0) = 0 := by simp [show 2 ≠ h by omega]
    conv_lhs => rw [← hk_sub]
    rw [cast_fareyLtNumCount_two_div_two_mul_sub_one hm1 hh2 hmul_le, h1h, h2h]
    push_cast
    ring

/-! ### Boundary Counterexamples on $F_5$ -/

private lemma fract_five_div_one : Int.fract ((5 : ℚ) / ((1 : ℕ) : ℚ)) = 0 := by
  rw [Int.fract_eq_iff]
  exact ⟨le_rfl, by norm_num, 5, by norm_num⟩

/-- At $(n, h, k) = (5, 1, 3)$ on $F_5$, all inequalities $0 < h < n$, $0 < k < 2 n / h - 1$, and
$\mathrm{Odd}(k)$ hold, while $\mathcal{N}_5^{2 / 3}(1) = 4 \ne 7 / 2$. -/
theorem counterexample_fareyLtNumCount_two_div_h_one :
    0 < 1 ∧ 1 < 5 ∧ 0 < 3 ∧ (3 : ℚ) < 2 * (5 : ℚ) / (1 : ℚ) - 1 ∧ Odd 3 ∧
      fareyLtNumCount 5 (2 / (3 : ℚ)) 1 = 4 ∧
      (5 : ℚ) * (((1 : ℕ).totient : ℚ) / (1 : ℚ)) - ((3 : ℚ) / 2) * ((1 : ℕ).totient : ℚ) -
          ∑ d ∈ (1 : ℕ).divisors,
            (ArithmeticFunction.moebius d : ℚ) * Int.fract ((5 : ℚ) / (d : ℚ)) =
        7 / 2 ∧
      (fareyLtNumCount 5 (2 / (3 : ℚ)) 1 : ℚ) ≠
        (5 : ℚ) * (((1 : ℕ).totient : ℚ) / (1 : ℚ)) - ((3 : ℚ) / 2) * ((1 : ℕ).totient : ℚ) -
          ∑ d ∈ (1 : ℕ).divisors,
            (ArithmeticFunction.moebius d : ℚ) * Int.fract ((5 : ℚ) / (d : ℚ)) := by
  have hcnt : fareyLtNumCount 5 (2 / (3 : ℚ)) 1 = 4 := by
    rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num,
      fareyLtNumCount_two_div_eq_card_coprime_Ioc (by decide) (by decide)]
    decide
  have hrhs :
      (5 : ℚ) * (((1 : ℕ).totient : ℚ) / (1 : ℚ)) - ((3 : ℚ) / 2) * ((1 : ℕ).totient : ℚ) -
          ∑ d ∈ (1 : ℕ).divisors,
            (ArithmeticFunction.moebius d : ℚ) * Int.fract ((5 : ℚ) / (d : ℚ)) =
        7 / 2 := by
    have hdiv : (1 : ℕ).divisors = {1} := by decide
    rw [hdiv, Finset.sum_singleton, Nat.totient_one, fract_five_div_one]
    norm_num
  refine ⟨by decide, by decide, by decide, by norm_num, by decide, hcnt, hrhs, ?_⟩
  rw [hcnt, hrhs]
  norm_num

/-- At $(n, h, k) = (5, 2, 3)$ on $F_5$, all inequalities $0 < h < n$, $0 < k < 2 n / h - 1$, and
$\mathrm{Odd}(k)$ hold, while $\mathcal{N}_5^{2 / 3}(2) = 1 \ne 3 / 2$. -/
theorem counterexample_fareyLtNumCount_two_div_h_two :
    0 < 2 ∧ 2 < 5 ∧ 0 < 3 ∧ (3 : ℚ) < 2 * (5 : ℚ) / (2 : ℚ) - 1 ∧ Odd 3 ∧
      fareyLtNumCount 5 (2 / (3 : ℚ)) 2 = 1 ∧
      (5 : ℚ) * (((2 : ℕ).totient : ℚ) / (2 : ℚ)) - ((3 : ℚ) / 2) * ((2 : ℕ).totient : ℚ) -
          ∑ d ∈ (2 : ℕ).divisors,
            (ArithmeticFunction.moebius d : ℚ) * Int.fract ((5 : ℚ) / (d : ℚ)) =
        3 / 2 ∧
      (fareyLtNumCount 5 (2 / (3 : ℚ)) 2 : ℚ) ≠
        (5 : ℚ) * (((2 : ℕ).totient : ℚ) / (2 : ℚ)) - ((3 : ℚ) / 2) * ((2 : ℕ).totient : ℚ) -
          ∑ d ∈ (2 : ℕ).divisors,
            (ArithmeticFunction.moebius d : ℚ) * Int.fract ((5 : ℚ) / (d : ℚ)) := by
  have hcnt : fareyLtNumCount 5 (2 / (3 : ℚ)) 2 = 1 := by
    rw [show (3 : ℚ) = ((3 : ℕ) : ℚ) by norm_num,
      fareyLtNumCount_two_div_eq_card_coprime_Ioc (by decide) (by decide)]
    decide
  have hrhs :
      (5 : ℚ) * (((2 : ℕ).totient : ℚ) / (2 : ℚ)) - ((3 : ℚ) / 2) * ((2 : ℕ).totient : ℚ) -
          ∑ d ∈ (2 : ℕ).divisors,
            (ArithmeticFunction.moebius d : ℚ) * Int.fract ((5 : ℚ) / (d : ℚ)) =
        3 / 2 := by
    have hdiv : (2 : ℕ).divisors = {1, 2} := by decide
    have hf2 : Int.fract ((5 : ℚ) / ((2 : ℕ) : ℚ)) = 1 / 2 := by
      rw [Int.fract_eq_iff]
      exact ⟨by norm_num, by norm_num, 2, by norm_num⟩
    have hmu2 : ArithmeticFunction.moebius 2 = -1 :=
      ArithmeticFunction.moebius_apply_prime Nat.prime_two
    rw [hdiv, Finset.sum_pair (by decide), Nat.totient_two, fract_five_div_one, hf2, hmu2]
    norm_num
  refine ⟨by decide, by decide, by decide, by norm_num, by decide, hcnt, hrhs, ?_⟩
  rw [hcnt, hrhs]
  norm_num

/-- At $(n, h, k) = (5, 3, 1)$ on $F_5$, all inequalities $0 < h$, $2 < h$, $h < n$,
$0 < k < 2 n / h - 1$, and $\mathrm{Odd}(k)$ hold, while $\mathcal{N}_5^{2 / 1}(3) = 2 \ne 3$. -/
theorem counterexample_fareyLtNumCount_two_div_k_one :
    0 < 3 ∧ 2 < 3 ∧ 3 < 5 ∧ 0 < 1 ∧ (1 : ℚ) < 2 * (5 : ℚ) / (3 : ℚ) - 1 ∧ Odd 1 ∧
      fareyLtNumCount 5 (2 / (1 : ℚ)) 3 = 2 ∧
      (5 : ℚ) * (((3 : ℕ).totient : ℚ) / (3 : ℚ)) - ((1 : ℚ) / 2) * ((3 : ℕ).totient : ℚ) -
          ∑ d ∈ (3 : ℕ).divisors,
            (ArithmeticFunction.moebius d : ℚ) * Int.fract ((5 : ℚ) / (d : ℚ)) =
        3 ∧
      (fareyLtNumCount 5 (2 / (1 : ℚ)) 3 : ℚ) ≠
        (5 : ℚ) * (((3 : ℕ).totient : ℚ) / (3 : ℚ)) - ((1 : ℚ) / 2) * ((3 : ℕ).totient : ℚ) -
          ∑ d ∈ (3 : ℕ).divisors,
            (ArithmeticFunction.moebius d : ℚ) * Int.fract ((5 : ℚ) / (d : ℚ)) := by
  have hcnt : fareyLtNumCount 5 (2 / (1 : ℚ)) 3 = 2 := by
    rw [fareyLtNumCount_eq_fareyNumCount_of_one_lt (by norm_num), fareyNumCount_five_three]
  have hrhs :
      (5 : ℚ) * (((3 : ℕ).totient : ℚ) / (3 : ℚ)) - ((1 : ℚ) / 2) * ((3 : ℕ).totient : ℚ) -
          ∑ d ∈ (3 : ℕ).divisors,
            (ArithmeticFunction.moebius d : ℚ) * Int.fract ((5 : ℚ) / (d : ℚ)) =
        3 := by
    have hdiv : (3 : ℕ).divisors = {1, 3} := by decide
    have htot3 : (3 : ℕ).totient = 2 := by decide
    have hf3 : Int.fract ((5 : ℚ) / ((3 : ℕ) : ℚ)) = 2 / 3 := by
      rw [Int.fract_eq_iff]
      exact ⟨by norm_num, by norm_num, 1, by norm_num⟩
    have hmu3 : ArithmeticFunction.moebius 3 = -1 :=
      ArithmeticFunction.moebius_apply_prime Nat.prime_three
    rw [hdiv, Finset.sum_pair (by decide), htot3, fract_five_div_one, hf3, hmu3]
    norm_num
  refine ⟨by decide, by decide, by decide, by decide, by norm_num, by decide, hcnt, hrhs, ?_⟩
  rw [hcnt, hrhs]
  norm_num

/-! ### Analytical Formula and $\mathrm{lcm}$-Periodicity for $I_n(2 / k)$ -/

/-- Analytical formula for the Farey rank $I_n(2 / k)$ over $\mathbb{Q}$ when $k$ is odd and
$2 < k \le n$:
$I_n(2 / k) = n \sum_{j=1}^{\lfloor 2 n / k \rfloor} \frac{\varphi(j)}{j} -
\frac{k}{2}\Phi(\lfloor 2 n / k \rfloor) -
\sum_{j=1}^{\lfloor 2 n / k \rfloor} \sum_{d \mid j} \mu(d)\{n / d\}$. -/
theorem cast_fareyRank_two_div {k n : ℕ} (hk_odd : Odd k) (hk : 2 < k) (hkn : k ≤ n) :
    (fareyRank n (2 / (k : ℚ)) : ℚ) =
      (n : ℚ) * ∑ j ∈ Finset.Icc 1 ((2 * n) / k), (j.totient : ℚ) / (j : ℚ) -
        ((k : ℚ) / 2) * (Nat.totientPartialSum ((2 * n) / k) : ℚ) -
        ∑ j ∈ Finset.Icc 1 ((2 * n) / k),
          ∑ d ∈ j.divisors, (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / (d : ℚ)) := by
  have hk_pos : 0 < k := by omega
  have hk1 : 1 < k := by omega
  let M := (2 * n) / k
  have hM2 : 2 ≤ M := (Nat.le_div_iff_mul_le hk_pos).mpr (by omega)
  rw [fareyRank_two_div_eq_sum hk_pos, Nat.cast_sum]
  have hcongr : ∑ j ∈ Finset.Icc 1 M, (fareyLtNumCount n (2 / (k : ℚ)) j : ℚ) =
      ∑ j ∈ Finset.Icc 1 M,
        ((n : ℚ) * ((j.totient : ℚ) / (j : ℚ)) - ((k : ℚ) / 2) * (j.totient : ℚ) -
          (∑ d ∈ j.divisors,
            (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / (d : ℚ))) +
          (if 1 = j then (1 / 2 : ℚ) else 0) - (if 2 = j then (1 / 2 : ℚ) else 0)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rcases Finset.mem_Icc.mp hj with ⟨hj1, hjM⟩
    exact cast_fareyLtNumCount_two_div_of_mul_le hj1 hk1 hk_odd
      ((Nat.le_div_iff_mul_le hk_pos).mp hjM)
  have h1mem : 1 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have h2mem : 2 ∈ Finset.Icc 1 M := Finset.mem_Icc.mpr ⟨by decide, hM2⟩
  have hdelta1 : (∑ j ∈ Finset.Icc 1 M, if 1 = j then (1 / 2 : ℚ) else 0) = 1 / 2 := by
    rw [Finset.sum_eq_single 1 (fun j _ hne ↦ by simp [hne.symm]) (fun hnot ↦ absurd h1mem hnot)]
    simp
  have hdelta2 : (∑ j ∈ Finset.Icc 1 M, if 2 = j then (1 / 2 : ℚ) else 0) = 1 / 2 := by
    rw [Finset.sum_eq_single 2 (fun j _ hne ↦ by simp [hne.symm]) (fun hnot ↦ absurd h2mem hnot)]
    simp
  rw [hcongr, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hdelta1, hdelta2,
    Nat.totientPartialSum_def, Nat.cast_sum]
  ring

/-- Shift identity for $I_n(2 / k)$ along multiples of $\mathrm{lcm}(1, \dots, c)$: for any even
integer $c > 1$, any odd integer $k > 2$, and any $p \in \mathbb{N}$, with
$k' = k + p\,\mathrm{lcm}(1, \dots, c)$, $n = c k / 2$, and $n' = c k' / 2$,
$I_{n'}(2 / k') = I_n(2 / k) + \frac{k' - k}{2}\bigl(c \sum_{j=1}^c \frac{\varphi(j)}{j} -
\Phi(c)\bigr)$. -/
theorem cast_fareyRank_two_div_add_lcm {c k : ℕ} (hc_even : Even c) (hc : 1 < c)
    (hk_odd : Odd k) (hk : 2 < k) (p : ℕ) :
    let k' := k + p * (Finset.Icc 1 c).lcm id
    let n := c * k / 2
    let n' := c * k' / 2
    (fareyRank n' (2 / (k' : ℚ)) : ℚ) =
      (fareyRank n (2 / (k : ℚ)) : ℚ) +
        (((k' : ℚ) - (k : ℚ)) / 2) *
          ((c : ℚ) * ∑ j ∈ Finset.Icc 1 c, (j.totient : ℚ) / (j : ℚ) -
            (Nat.totientPartialSum c : ℚ)) := by
  intro k' n n'
  obtain ⟨m, hm⟩ := even_iff_two_dvd.mp hc_even
  have hm_pos : 0 < m := by omega
  have hn_eq : n = m * k := by
    dsimp only [n]
    rw [hm, mul_assoc]
    exact Nat.mul_div_right (m * k) (by decide)
  have hn'_eq : n' = m * k' := by
    dsimp only [n']
    rw [hm, mul_assoc]
    exact Nat.mul_div_right (m * k') (by decide)
  have h2n : 2 * n = c * k := by rw [hn_eq, hm, mul_assoc]
  have h2n' : 2 * n' = c * k' := by rw [hn'_eq, hm, mul_assoc]
  have hk_pos : 0 < k := by omega
  have hk'_gt2 : 2 < k' := lt_of_lt_of_le hk (Nat.le_add_right k _)
  have hk'_pos : 0 < k' := by omega
  have hdiv_n : (2 * n) / k = c := by rw [h2n, Nat.mul_div_cancel c hk_pos]
  have hdiv_n' : (2 * n') / k' = c := by rw [h2n', Nat.mul_div_cancel c hk'_pos]
  have hkn : k ≤ n := by
    rw [hn_eq]
    exact Nat.le_mul_of_pos_left k hm_pos
  have hk'n' : k' ≤ n' := by
    rw [hn'_eq]
    exact Nat.le_mul_of_pos_left k' hm_pos
  have h2_mem : 2 ∈ Finset.Icc 1 c := Finset.mem_Icc.mpr ⟨by decide, by omega⟩
  have h2_dvd_L : 2 ∣ (Finset.Icc 1 c).lcm id := Finset.dvd_lcm (f := (id : ℕ → ℕ)) h2_mem
  have hk'_odd : Odd k' :=
    hk_odd.add_even (even_iff_two_dvd.mpr (dvd_mul_of_dvd_right h2_dvd_L p))
  have hfract_eq :
      (∑ j ∈ Finset.Icc 1 c,
          ∑ d ∈ j.divisors,
            (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n' : ℚ) / (d : ℚ))) =
        ∑ j ∈ Finset.Icc 1 c,
          ∑ d ∈ j.divisors,
            (ArithmeticFunction.moebius d : ℚ) * Int.fract ((n : ℚ) / (d : ℚ)) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    obtain ⟨q, hq⟩ := Finset.dvd_lcm (f := (id : ℕ → ℕ)) hj
    have hn'_shift : n' = n + (m * p * q) * j := by
      rw [hn'_eq, hn_eq]
      dsimp only [k']
      rw [hq]
      dsimp only [id]
      ring
    rw [hn'_shift, Nat.sum_divisors_moebius_fract_add_mul j n (m * p * q)]
  have hnQ : (n : ℚ) = (c : ℚ) * (k : ℚ) / 2 := by
    have hQ := congrArg (Nat.cast : ℕ → ℚ) h2n
    push_cast at hQ
    linarith
  have hn'Q : (n' : ℚ) = (c : ℚ) * (k' : ℚ) / 2 := by
    have hQ := congrArg (Nat.cast : ℕ → ℚ) h2n'
    push_cast at hQ
    linarith
  rw [cast_fareyRank_two_div hk'_odd hk'_gt2 hk'n', cast_fareyRank_two_div hk_odd hk hkn,
    hdiv_n', hdiv_n, hfract_eq, hn'Q, hnQ]
  ring

/-! ### Joint Intended-Domain Non-Vacuity Witness -/

/-- Joint inhabitation of the equal-numerator and $2 / k$ Farey rank domain hypotheses on the
concrete tuple $(n, h, k, c, p) = (12, 5, 3, 4, 1)$, with explicit positive evaluations
$\mathcal{N}_{12}(5) = 6$, $\mathcal{N}_{12}^{2 / 3}(5) = 4$, and $I_{12}(2 / 3) = 30$. -/
theorem exists_intended_domain_farey_two_div_witness :
    ∃ n h k c p : ℕ,
      2 < h ∧ (h : ℚ) < (n : ℚ) / 2 ∧ 1 < k ∧ 2 < k ∧ k ≤ n ∧ Odd k ∧
        (k : ℚ) < 2 * (n : ℚ) / (h : ℚ) - 1 ∧ Even c ∧ 1 < c ∧ 0 < p ∧
        fareyNumCount n h = 6 ∧
        fareyLtNumCount n (2 / (k : ℚ)) h = 4 ∧
        fareyRank n (2 / (k : ℚ)) = 30 := by
  refine ⟨12, 5, 3, 4, 1, by decide, by norm_num, by decide, by decide, by decide, by decide,
    by norm_num, by decide, by decide, by decide, ?_, ?_, ?_⟩
  · rw [fareyNumCount_eq_card_coprime_Ioc (by decide) (by decide)]
    decide
  · rw [fareyLtNumCount_two_div_eq_card_coprime_Ioc (by decide) (by decide)]
    decide
  · rw [fareyRank_two_div_eq_sum (by decide)]
    have hcongr : ∀ j ∈ Finset.Icc 1 ((2 * 12) / 3),
        fareyLtNumCount 12 (2 / ((3 : ℕ) : ℚ)) j =
          ((Finset.Ioc ((j * 3) / 2) 12).filter (j.Coprime ·)).card := fun j hj ↦
      fareyLtNumCount_two_div_eq_card_coprime_Ioc (Finset.mem_Icc.mp hj).1 (by decide)
    rw [Finset.sum_congr rfl hcongr]
    decide

end Rat

end Papers.arxiv_2404_08283
