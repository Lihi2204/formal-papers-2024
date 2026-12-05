module

/-
Source paper provenance (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Yasuo Ohno and Mika Sakata,
"On congruence properties of poly-Bernoulli numbers with negative upper-indices",
arXiv:2409.18404v1 (2024), https://arxiv.org/abs/2409.18404v1.
Source preprint dedicated to the public domain under CC0 1.0 Universal Public Domain Dedication
(https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see Section 4(b)
of https://creativecommons.org/publicdomain/zero/1.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors is implied.
See Papers/arxiv_2409_18404/README.md.
-/

public import PaperLib.Combinatorics.GaleRyser.Lonesum
public import PaperLib.NumberTheory.BernoulliPolynomial.NegativeOrder

/-!
# Periodicity of Negative-Order Poly-Bernoulli Numbers and Lonesum Matrix Counts

This module formalizes Section 2 of Yasuo Ohno and Mika Sakata,
*"On congruence properties of poly-Bernoulli numbers with negative upper-indices"*
(`arXiv:2409.18404v1`).

For nonpositive upper index $-k$ ($k \in \mathbb{N}$), Kaneko's poly-Bernoulli numbers
$B_n^{(-k)}$ take positive integer values (`Bernoulli.negPolyBernoulli k n`) and coincide, by
Brewbaker's relation, with the number $L(k, n)$ of $k \times n$ lonesum $(0, 1)$-matrices
(`Matrix.lonesumCount k n`). Using Kaneko's duality formulas and Euler's totient theorem, we
establish:

1. **Brewbaker's relation**: $(L(k, m) : \mathbb{Z}) = B_m^{[-k]}$ and
   $(L(k, m) : \mathbb{Q}) = B_m^{(-k)}$ for all $k, m \in \mathbb{N}$.
2. **Prime-power periodicity of $B_n^{(-k)}$**: for every prime $p$, all $k, N \in \mathbb{N}$,
   and all $n, m \ge N$ with $n \equiv m \pmod{\varphi(p^N)}$,
   $B_n^{[-k]} \equiv B_m^{[-k]} \pmod{p^N}$.
3. **Composite-modulus periodicity of $B_n^{(-k)}$ and $L(k, n)$**: for every positive integer
   $M \ge 1$, every $k \in \mathbb{N}$, and all $n, m$ at least the maximum prime-factorization
   exponent of $M$ satisfying $n \equiv m \pmod{\varphi(M)}$, both
   $B_n^{[-k]} \equiv B_m^{[-k]} \pmod{M}$ and $L(k, n) \equiv L(k, m) \pmod{M}$ hold.
4. **Prime-power periodicity of companion numbers $C_n^{(-k)}$**: for every prime $p$, every
   positive order $k \ge 1$, every $N \in \mathbb{N}$, and all $n, m \ge N$ with
   $n \equiv m \pmod{\varphi(p^N)}$, $C_n^{[-k]} \equiv C_m^{[-k]} \pmod{p^N}$.
5. **Intended-domain composite and prime-power benchmarks**: explicit instantiations at the
   composite modulus $M = 12 = 2^2 \cdot 3$ ($\varphi(12) = 4$, threshold $n \ge 2$) and the odd
   prime-square modulus $3^2 = 9$ ($\varphi(9) = 6$, threshold $n \ge 2$).

## Main declarations

* `Papers.arxiv_2409_18404.cast_lonesumCount_eq_negPolyBernoulli`,
  `Papers.arxiv_2409_18404.cast_rat_lonesumCount_eq_intPolyBernoulli`: Brewbaker's identity
  $L(k, m) = B_m^{(-k)}$ in $\mathbb{Z}$ and $\mathbb{Q}$.
* `Papers.arxiv_2409_18404.negPolyBernoulli_modEq_of_modEq_totient_prime_pow`: prime-power
  periodicity of `Bernoulli.negPolyBernoulli` modulo $p^N$ with period $\varphi(p^N)$ for
  $n, m \ge N$.
* `Papers.arxiv_2409_18404.negPolyBernoulli_modEq_of_modEq_totient`,
  `Papers.arxiv_2409_18404.negPolyBernoulli_modEq_of_modEq_totient_sup`: general modulus-$M$
  periodicity of `Bernoulli.negPolyBernoulli` with period $\varphi(M)$ in prime-divisor and
  `Finset.sup` forms.
* `Papers.arxiv_2409_18404.lonesumCount_modEq_of_modEq_totient`,
  `Papers.arxiv_2409_18404.lonesumCount_modEq_of_modEq_totient_sup`: general modulus-$M$
  periodicity of `Matrix.lonesumCount` with period $\varphi(M)$ in prime-divisor and `Finset.sup`
  forms.
* `Papers.arxiv_2409_18404.negPolyBernoulliC_modEq_of_modEq_totient_prime_pow`: prime-power
  periodicity of type-$C$ companion poly-Bernoulli numbers `Bernoulli.negPolyBernoulliC` for
  $1 \le k$.
* `Papers.arxiv_2409_18404.negPolyBernoulli_add_four_modEq_twelve`,
  `Papers.arxiv_2409_18404.lonesumCount_add_four_modEq_twelve`,
  `Papers.arxiv_2409_18404.negPolyBernoulliC_add_six_modEq_nine`: non-degenerate intended-domain
  instantiations modulo $12 = 2^2 \cdot 3$ and $9 = 3^2$.

## Source correspondence

Corresponds to Section 2 of `arXiv:2409.18404v1` (`main.tex`, lines 126--231):

* `\label{Brew}` (line 191): `Papers.arxiv_2409_18404.cast_lonesumCount_eq_negPolyBernoulli`,
  `Papers.arxiv_2409_18404.cast_rat_lonesumCount_eq_intPolyBernoulli`.
* `\label{period1}` (line 132):
  `Papers.arxiv_2409_18404.negPolyBernoulli_modEq_of_modEq_totient_prime_pow`
  (generalized from $k, N \ge 1$ to all $k, N \in \mathbb{N}$).
* `\label{BcongM}` (line 165):
  `Papers.arxiv_2409_18404.negPolyBernoulli_modEq_of_modEq_totient`,
  `Papers.arxiv_2409_18404.negPolyBernoulli_modEq_of_modEq_totient_sup` (generalized from
  $k \ge 1$ to all $k \in \mathbb{N}$).
* Unlabelled lonesum periodicity theorem (line 195):
  `Papers.arxiv_2409_18404.lonesumCount_modEq_of_modEq_totient`,
  `Papers.arxiv_2409_18404.lonesumCount_modEq_of_modEq_totient_sup` (generalized from $k \ge 1$
  to all $k \in \mathbb{N}$).
* `\label{period1'}` (line 205):
  `Papers.arxiv_2409_18404.negPolyBernoulliC_modEq_of_modEq_totient_prime_pow`
  (generalized from $N \ge 1$ to all $N \in \mathbb{N}$, retaining $1 \le k$).

## Formalization Notes

None.
-/

@[expose] public section

open Bernoulli Matrix

namespace Papers.arxiv_2409_18404

/-! ### 1. Brewbaker's relation between lonesum matrices and poly-Bernoulli numbers -/

/-- **Brewbaker's relation** in $\mathbb{Z}$: for all $k, m \in \mathbb{N}$, the number
`Matrix.lonesumCount k m` of $k \times m$ lonesum $(0, 1)$-matrices equals the integer-valued
poly-Bernoulli number `Bernoulli.negPolyBernoulli k m` ($B_m^{[-k]}$). -/
theorem cast_lonesumCount_eq_negPolyBernoulli (k m : ℕ) :
    (lonesumCount k m : ℤ) = negPolyBernoulli k m := by
  rw [lonesumCount_eq_sum_stirlingSecond, negPolyBernoulli_eq_sum_stirlingSecond,
    Nat.min_comm]
  push_cast
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Brewbaker's relation** in $\mathbb{Q}$: for all $k, m \in \mathbb{N}$, casting
`Matrix.lonesumCount k m` to $\mathbb{Q}$ gives `Bernoulli.intPolyBernoulli (-k) m`
($B_m^{(-k)}$). -/
theorem cast_rat_lonesumCount_eq_intPolyBernoulli (k m : ℕ) :
    (lonesumCount k m : ℚ) = intPolyBernoulli (-(k : ℤ)) m := by
  rw [← cast_negPolyBernoulli, ← cast_lonesumCount_eq_negPolyBernoulli, Int.cast_natCast]

/-! ### 2. Prime-power and composite periodicity of negative-order poly-Bernoulli numbers -/

private lemma pow_modEq_of_le_of_modEq_totient {a M n m : ℕ} (ha : a.Coprime M) (hle : m ≤ n)
    (hnm : n ≡ m [MOD M.totient]) : a ^ n ≡ a ^ m [MOD M] := by
  obtain ⟨q, hq⟩ := (Nat.modEq_iff_dvd' hle).mp hnm.symm
  have hn_eq : n = m + M.totient * q := by omega
  rw [hn_eq, pow_add, pow_mul]
  simpa only [one_pow, mul_one] using ((Nat.ModEq.pow_totient ha).pow q).mul_left (a ^ m)

private lemma pow_modEq_of_modEq_totient {a M n m : ℕ} (ha : a.Coprime M)
    (hnm : n ≡ m [MOD M.totient]) : a ^ n ≡ a ^ m [MOD M] := by
  rcases le_total m n with hle | hle
  · exact pow_modEq_of_le_of_modEq_totient ha hle hnm
  · exact (pow_modEq_of_le_of_modEq_totient ha hle hnm.symm).symm

private lemma natCast_pow_modEq_of_modEq_totient_prime_pow {p N n m : ℕ} (hp : p.Prime) (a : ℕ)
    (hn : N ≤ n) (hm : N ≤ m) (hnm : n ≡ m [MOD Nat.totient (p ^ N)]) :
    (a : ℤ) ^ n ≡ (a : ℤ) ^ m [ZMOD (p ^ N : ℤ)] := by
  rw [← Nat.cast_pow, ← Nat.cast_pow, ← Nat.cast_pow, Int.natCast_modEq_iff]
  by_cases hdiv : p ∣ a
  · have hdvd_n : p ^ N ∣ a ^ n := (pow_dvd_pow_of_dvd hdiv N).trans (Nat.pow_dvd_pow a hn)
    have hdvd_m : p ^ N ∣ a ^ m := (pow_dvd_pow_of_dvd hdiv N).trans (Nat.pow_dvd_pow a hm)
    exact (Nat.modEq_zero_iff_dvd.mpr hdvd_n).trans (Nat.modEq_zero_iff_dvd.mpr hdvd_m).symm
  · have hcop : a.Coprime (p ^ N) := (hp.coprime_iff_not_dvd.mpr hdiv).symm.pow_right N
    exact pow_modEq_of_modEq_totient hcop hnm

private lemma int_modEq_sum {ι : Type*} (s : Finset ι) {f g : ι → ℤ} {d : ℤ}
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD d]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD d] := by
  rw [Int.modEq_iff_dvd, ← Finset.sum_sub_distrib]
  exact Finset.dvd_sum fun i hi ↦ Int.modEq_iff_dvd.mp (h i hi)

/-- **Prime-power periodicity of negative-order poly-Bernoulli numbers**: for every prime $p$, all
$k, N \in \mathbb{N}$, and all $n, m \ge N$ satisfying $n \equiv m \pmod{\varphi(p^N)}$, one has
$B_n^{[-k]} \equiv B_m^{[-k]} \pmod{p^N}$ in $\mathbb{Z}$ (including $k = 0$, where
$B_n^{[0]} = 1$, and $N = 0$, where $p^0 = 1$). -/
theorem negPolyBernoulli_modEq_of_modEq_totient_prime_pow {p N n m : ℕ} (hp : p.Prime) (k : ℕ)
    (hn : N ≤ n) (hm : N ≤ m) (hnm : n ≡ m [MOD Nat.totient (p ^ N)]) :
    negPolyBernoulli k n ≡ negPolyBernoulli k m [ZMOD (p ^ N : ℤ)] := by
  rw [negPolyBernoulli_symm k n, negPolyBernoulli_symm k m, negPolyBernoulli_def,
    negPolyBernoulli_def]
  refine int_modEq_sum _ fun l _ ↦ ?_
  rw [← Nat.cast_add_one]
  exact (natCast_pow_modEq_of_modEq_totient_prime_pow hp (l + 1) hn hm hnm).mul_left _

/-- **Composite-modulus periodicity of negative-order poly-Bernoulli numbers**: for every positive
integer $M \ge 1$, every $k \in \mathbb{N}$, and all $n, m \in \mathbb{N}$ such that
$v_p(M) \le n$ and $v_p(M) \le m$ for every prime factor $p$ of $M$ and
$n \equiv m \pmod{\varphi(M)}$, one has $B_n^{[-k]} \equiv B_m^{[-k]} \pmod{M}$ in $\mathbb{Z}$
(including $k = 0$, where $B_n^{[0]} = 1$). -/
theorem negPolyBernoulli_modEq_of_modEq_totient {M n m : ℕ} (hM : 1 ≤ M) (k : ℕ)
    (hn : ∀ p ∈ M.primeFactors, M.factorization p ≤ n)
    (hm : ∀ p ∈ M.primeFactors, M.factorization p ≤ m)
    (hnm : n ≡ m [MOD M.totient]) :
    negPolyBernoulli k n ≡ negPolyBernoulli k m [ZMOD (M : ℤ)] := by
  rw [Int.modEq_iff_dvd, Int.natCast_dvd]
  set D := (negPolyBernoulli k m - negPolyBernoulli k n).natAbs
  rcases eq_or_ne D 0 with hD0 | hD
  · rw [hD0]
    exact dvd_zero M
  · rw [← Nat.factorization_le_iff_dvd (Nat.pos_iff_ne_zero.mp hM) hD, Finsupp.le_def]
    intro p
    by_cases hp_mem : p ∈ M.primeFactors
    · have hp : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
      have htot : (p ^ M.factorization p).totient ∣ M.totient :=
        Nat.totient_dvd_of_dvd (Nat.ordProj_dvd M p)
      have hcong :
          negPolyBernoulli k n ≡ negPolyBernoulli k m [ZMOD ((p ^ M.factorization p : ℕ) : ℤ)] := by
        rw [Nat.cast_pow]
        exact negPolyBernoulli_modEq_of_modEq_totient_prime_pow hp k (hn p hp_mem) (hm p hp_mem)
          (hnm.of_dvd htot)
      have hdvd : p ^ M.factorization p ∣ D :=
        Int.natCast_dvd.mp (Int.modEq_iff_dvd.mp hcong)
      have hle :=
        (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hD).mpr hdvd p
      simpa [hp.factorization] using hle
    · rw [← Nat.support_factorization, Finsupp.mem_support_iff, Classical.not_not] at hp_mem
      rw [hp_mem]
      exact Nat.zero_le _

/-- **Composite-modulus periodicity of negative-order poly-Bernoulli numbers (`Finset.sup`
threshold form)**: for $M \ge 1$, every $k \in \mathbb{N}$, and all $n, m \ge \max_{p \mid M}
v_p(M)$ satisfying $n \equiv m \pmod{\varphi(M)}$, one has
$B_n^{[-k]} \equiv B_m^{[-k]} \pmod{M}$ in $\mathbb{Z}$. -/
theorem negPolyBernoulli_modEq_of_modEq_totient_sup {M n m : ℕ} (hM : 1 ≤ M) (k : ℕ)
    (hn : M.primeFactors.sup M.factorization ≤ n)
    (hm : M.primeFactors.sup M.factorization ≤ m)
    (hnm : n ≡ m [MOD M.totient]) :
    negPolyBernoulli k n ≡ negPolyBernoulli k m [ZMOD (M : ℤ)] :=
  negPolyBernoulli_modEq_of_modEq_totient hM k (Finset.sup_le_iff.mp hn)
    (Finset.sup_le_iff.mp hm) hnm

/-! ### 3. Periodicity of lonesum matrix counts modulo $M$ -/

/-- **Periodicity of lonesum matrix counts modulo $M$**: for every positive integer $M \ge 1$,
every $k \in \mathbb{N}$, and all $n, m \in \mathbb{N}$ such that $v_p(M) \le n$ and
$v_p(M) \le m$ for every prime factor $p$ of $M$ and $n \equiv m \pmod{\varphi(M)}$, the numbers
of lonesum matrices satisfy `Matrix.lonesumCount k n ≡ Matrix.lonesumCount k m [MOD M]`
(including $k = 0$, where `Matrix.lonesumCount 0 n = 1`). -/
theorem lonesumCount_modEq_of_modEq_totient {M n m : ℕ} (hM : 1 ≤ M) (k : ℕ)
    (hn : ∀ p ∈ M.primeFactors, M.factorization p ≤ n)
    (hm : ∀ p ∈ M.primeFactors, M.factorization p ≤ m)
    (hnm : n ≡ m [MOD M.totient]) :
    lonesumCount k n ≡ lonesumCount k m [MOD M] := by
  rw [← Int.natCast_modEq_iff, cast_lonesumCount_eq_negPolyBernoulli,
    cast_lonesumCount_eq_negPolyBernoulli]
  exact negPolyBernoulli_modEq_of_modEq_totient hM k hn hm hnm

/-- **Periodicity of lonesum matrix counts modulo $M$ (`Finset.sup` threshold form)**: for
$M \ge 1$, every $k \in \mathbb{N}$, and all $n, m \ge \max_{p \mid M} v_p(M)$ satisfying
$n \equiv m \pmod{\varphi(M)}$, one has
`Matrix.lonesumCount k n ≡ Matrix.lonesumCount k m [MOD M]`. -/
theorem lonesumCount_modEq_of_modEq_totient_sup {M n m : ℕ} (hM : 1 ≤ M) (k : ℕ)
    (hn : M.primeFactors.sup M.factorization ≤ n)
    (hm : M.primeFactors.sup M.factorization ≤ m)
    (hnm : n ≡ m [MOD M.totient]) :
    lonesumCount k n ≡ lonesumCount k m [MOD M] :=
  lonesumCount_modEq_of_modEq_totient hM k (Finset.sup_le_iff.mp hn)
    (Finset.sup_le_iff.mp hm) hnm

/-! ### 4. Prime-power periodicity of type-$C$ companion poly-Bernoulli numbers -/

/-- **Prime-power periodicity of type-$C$ poly-Bernoulli numbers**: for every prime $p$, every
positive integer $k \ge 1$, every $N \in \mathbb{N}$, and all $n, m \ge N$ satisfying
$n \equiv m \pmod{\varphi(p^N)}$, the companion poly-Bernoulli numbers satisfy
$C_n^{[-k]} \equiv C_m^{[-k]} \pmod{p^N}$ in $\mathbb{Z}$. -/
theorem negPolyBernoulliC_modEq_of_modEq_totient_prime_pow {p k N n m : ℕ} (hp : p.Prime)
    (hk : 1 ≤ k) (hn : N ≤ n) (hm : N ≤ m) (hnm : n ≡ m [MOD Nat.totient (p ^ N)]) :
    negPolyBernoulliC k n ≡ negPolyBernoulliC k m [ZMOD (p ^ N : ℤ)] := by
  rw [← Nat.sub_add_cancel hk, negPolyBernoulliC_succ_symm (k - 1) n,
    negPolyBernoulliC_succ_symm (k - 1) m, negPolyBernoulliC_def, negPolyBernoulliC_def]
  refine int_modEq_sum _ fun l _ ↦ ?_
  rw [← Nat.cast_add_one]
  exact (natCast_pow_modEq_of_modEq_totient_prime_pow hp (l + 1) (Nat.le_add_right_of_le hn)
    (Nat.le_add_right_of_le hm) (hnm.add_right 1)).mul_left _

/-! ### 5. Concrete intended-domain periodicity benchmarks -/

/-- Intended-domain composite-modulus benchmark for `Bernoulli.negPolyBernoulli` at
$M = 12 = 2^2 \cdot 3$ ($\varphi(12) = 4$, maximum prime-power exponent $2$): for all
$k \in \mathbb{N}$ and $n \ge 2$, $B_{n+4}^{[-k]} \equiv B_n^{[-k]} \pmod{12}$. -/
theorem negPolyBernoulli_add_four_modEq_twelve (k : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    negPolyBernoulli k (n + 4) ≡ negPolyBernoulli k n [ZMOD 12] := by
  have h12 : (12 : ℕ) = 2 ^ 2 * 3 := by norm_num
  have hsup : (12 : ℕ).primeFactors.sup (12 : ℕ).factorization ≤ 2 := by
    rw [Finset.sup_le_iff]
    intro p _
    rw [h12, Nat.factorization_mul (by norm_num) (by norm_num),
      Nat.Prime.factorization_pow Nat.prime_two, Nat.prime_three.factorization]
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> omega
  have htot : (12 : ℕ).totient = 4 := by decide
  have hmod : n + 4 ≡ n [MOD (12 : ℕ).totient] := by
    rw [htot]
    simp [Nat.ModEq]
  exact negPolyBernoulli_modEq_of_modEq_totient_sup (M := 12) (by decide) k
    (hsup.trans (Nat.le_add_right_of_le hn)) (hsup.trans hn) hmod

/-- Intended-domain prime-power benchmark for `Bernoulli.negPolyBernoulliC` at $p = 3$, $N = 2$
($3^2 = 9$, $\varphi(9) = 6$): for all $k \ge 1$ and $n \ge 2$,
$C_{n+6}^{[-k]} \equiv C_n^{[-k]} \pmod{9}$. -/
theorem negPolyBernoulliC_add_six_modEq_nine {k n : ℕ} (hk : 1 ≤ k) (hn : 2 ≤ n) :
    negPolyBernoulliC k (n + 6) ≡ negPolyBernoulliC k n [ZMOD 9] := by
  have htot : Nat.totient (3 ^ 2) = 6 := by decide
  have hmod : n + 6 ≡ n [MOD Nat.totient (3 ^ 2)] := by
    rw [htot]
    simp [Nat.ModEq]
  rw [show (9 : ℤ) = (3 : ℤ) ^ 2 by norm_num]
  exact negPolyBernoulliC_modEq_of_modEq_totient_prime_pow Nat.prime_three hk
    (Nat.le_add_right_of_le hn) hn hmod

/-- Intended-domain composite-modulus benchmark for `Matrix.lonesumCount` at
$M = 12 = 2^2 \cdot 3$ ($\varphi(12) = 4$, maximum prime-power exponent $2$): for all
$k \in \mathbb{N}$ and $n \ge 2$,
`Matrix.lonesumCount k (n + 4) ≡ Matrix.lonesumCount k n [MOD 12]`. -/
theorem lonesumCount_add_four_modEq_twelve (k : ℕ) {n : ℕ} (hn : 2 ≤ n) :
    lonesumCount k (n + 4) ≡ lonesumCount k n [MOD 12] := by
  rw [← Int.natCast_modEq_iff, cast_lonesumCount_eq_negPolyBernoulli,
    cast_lonesumCount_eq_negPolyBernoulli]
  exact negPolyBernoulli_add_four_modEq_twelve k hn

end Papers.arxiv_2409_18404
