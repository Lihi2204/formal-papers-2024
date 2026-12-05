module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anay Aggarwal, Manu Isaacs,
   "An Elementary Method For Fast Modular Exponentiation With Factored Modulus",
   arXiv:2401.10497, https://arxiv.org/abs/2401.10497. Original paper copyright (c) 2024
   Anay Aggarwal, Manu Isaacs, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.ModEq
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Factored Moduli, Inverse Pairs, and Truncated Binomial Modular Reduction

Algebraic and number-theoretic core of Section 3 of Anay Aggarwal and Manu Isaacs,
*An Elementary Method For Fast Modular Exponentiation With Factored Modulus* (`arXiv:2401.10497`),
formalized under standard Lean axioms.

Given a positive integer $m = \prod_{i=1}^k p_i^{e_i}$ with known prime factorization and exponent
parameters $t_i \in [1, e_i]$, Section 3 reduces modular exponentiation $a^n \bmod m$ for
$\gcd(a, m) = 1$ to computing $a^r \bmod m$ and $a^\Phi \bmod m$ for the submodulus
$T = \prod_{i=1}^k p_i^{t_i}$ and $\Phi = \varphi(T)$, followed by evaluating the truncated
binomial sum
$$a^n \equiv a^r \sum_{i=0}^{\ell - 1} \binom{q}{i} (a^\Phi - 1)^i \pmod{m}$$
where $n = q \Phi + r$ and $\ell = 1 + \max_i \lfloor e_i / t_i \rfloor$.

## Main declarations

- **Canonical factored modulus (`Nat.FactoredModulus`)**:
  - `Nat.FactoredModulus`, `Nat.FactoredModulus.modulus`, `Nat.FactoredModulus.subModulus`,
    `Nat.FactoredModulus.subTotient`, `Nat.FactoredModulus.truncLen`, `Nat.FactoredModulus.ofPos`,
    `Nat.FactoredModulus.primeFactors_modulus`, `Nat.FactoredModulus.factorization_modulus`,
    `Nat.FactoredModulus.totient_subModulus`, `Nat.FactoredModulus.subModulus_dvd_modulus`,
    `Nat.FactoredModulus.modulus_dvd_subModulus_pow_truncLen`, `Nat.FactoredModulus.modulus_ofPos`.
  - Concrete benchmark instances: `Nat.factoredTwenty` ($2^2 \cdot 5^1 = 20$),
    `Nat.factoredElevenCubed` ($11^3 = 1331$), `Nat.factoredThreeCubed` ($3^3 = 27$), and
    `Nat.factoredComposite1458` ($2^1 \cdot 3^6 = 1458$).
- **Inverse pairs (`Nat.primePartOf`, `Nat.inversePair`)**:
  - `Nat.primePartOf`, `Nat.inversePair`, `Nat.primePartOf_dvd`, `Nat.coprime_div_primePartOf`,
    `Nat.mul_inversePair_fst_eq_snd`, `Nat.inversePair_snd_mul_fst_inv_eq`,
    `Nat.inversePair_one`, `Nat.inversePair_twenty_twelve`.
- **Recursive modular inverses and inverse pairs**:
  - `ZMod.inv_eq_neg_mod_inv_mul_div`, `ZMod.inv_one_neg_mod_counterexample`.
  - `Nat.inversePair_rec_of_coprime_mod`, `Nat.inversePair_rec_of_prime`,
    `Nat.inversePair_rec_of_one_lt_primePartOf`, `Nat.inversePair_prime_pow_hensel_rec`.
  - `Nat.inversePair_rec_counterexample_twenty_seven`,
    `Nat.inversePair_rec_counterexample_twenty_six`.
- **Shrinking-modulus binomial reduction and truncated binomial modular exponentiation**:
  - `Nat.binomModulus`, `Nat.binomModulus_eq_div_gcd_factorial`,
    `Nat.coprime_div_gcd_binomModulus_succ`, `Nat.binomModulus_step_modEq`,
    `Nat.modBinom`, `Nat.modBinom_modEq_choose`,
    `Nat.FactoredModulus.modulus_dvd_binomModulus_mul_pow`,
    `Nat.FactoredModulus.cast_mul_pow_eq_choose_mul_pow`,
    `Nat.FactoredModulus.subModulus_dvd_pow_subTotient_mod_sub_one`,
    `ZMod.pow_eq_pow_mod_mul_truncBinom`, `ZMod.pow_eq_pow_mod_mul_modBinom_sum`,
    `ZMod.seven_pow_123_mod_eleven_cubed`.
  - `Nat.truncLen_off_by_one_counterexample`, `Nat.naiveAlg4Choose`,
    `Nat.naiveAlg4Choose_composite_counterexample`.

## Source correspondence

- Section 2–3 factored modulus setup ($m = \prod_{i=1}^k p_i^{e_i}$, $T = \prod_{i=1}^k p_i^{t_i}$,
  $\Phi = \varphi(T)$, $\ell = 1 + H_{\mathcal{T}}(m)$): `Nat.FactoredModulus` and its API.
- Section 3, Definition 3.2 and Example 1: `Nat.primePartOf`,
  `Nat.inversePair`, `Nat.mul_inversePair_fst_eq_snd`, `Nat.inversePair_twenty_twelve`.
- Section 3, Lemma 3.3: `ZMod.inv_eq_neg_mod_inv_mul_div` (and
  boundary note `ZMod.inv_one_neg_mod_counterexample`).
- Section 3, Lemma 3.4 and Algorithms 2–3:
  `Nat.inversePair_rec_of_coprime_mod`, `Nat.inversePair_rec_of_prime`,
  `Nat.inversePair_rec_of_one_lt_primePartOf`, and prime-power Hensel lift
  `Nat.inversePair_prime_pow_hensel_rec`.
- Section 3, Theorem 3.1, Example 3, and Algorithm 4 algebraic core:
  `Nat.binomModulus`, `Nat.binomModulus_step_modEq`,
  `Nat.FactoredModulus.modulus_dvd_binomModulus_mul_pow`, `ZMod.pow_eq_pow_mod_mul_truncBinom`,
  `ZMod.pow_eq_pow_mod_mul_modBinom_sum`, `ZMod.seven_pow_123_mod_eleven_cubed`.

## Formalization Notes

Statement discrepancies and formalization notes on `arXiv:2401.10497`:

- **Lemma 3.3 at $a = 1$**: For $m \ge 2$ and $a = 1$, every integer
  in $\{1, \dots, a\} = \{1\}$ is invertible modulo $m$, while $m \bmod 1 = 0$ is not invertible and
  $\lfloor m / 1 \rfloor = m \equiv 0 \pmod{m}$ makes the right-hand side vanish modulo $m$ under
  any interpretation of $0^{-1}$ (`ZMod.inv_one_neg_mod_counterexample`). Requiring $2 \le a$ makes
  the identity hold unconditionally (`ZMod.inv_eq_neg_mod_inv_mul_div`).
- **Lemma 3.4 and Algorithm 2 when $v_n = 1$ and
  $v_{m \bmod n} > 1$**:
  The proof of Lemma 3.4 writes $\gcd(r, m) = 1$ for $r = m \bmod n$ when $\gcd(n, m) = 1$, whereas
  Euclidean division gives $\gcd(r, n) = \gcd(m, n) = 1$ rather than $\gcd(r, m) = 1$. For prime
  powers such as $m = 27, n = 8$ ($r = 3, v_r = 3$), dividing $q n + r \equiv 0 \pmod{m}$ by $v_r$
  only determines $n^{-1}$ modulo $m / v_r = 9$, and both line 320 and Algorithm 2 line 395 differ
  from $8^{-1} \equiv 17 \pmod{27}$ (`Nat.inversePair_rec_counterexample_twenty_seven`); one Newton
  (Hensel) step recovers the exact modulo-$p^e$ inverse in $O(1)$ operations because
  $2 \nu_p(r) < e$ (`Nat.inversePair_prime_pow_hensel_rec`). For composite moduli such as
  $m = 26, n = 11$ ($q = 2, r = 4$), $v_r = 4$ need not even divide $q = 2$
  (`Nat.inversePair_rec_counterexample_twenty_six`).
- **Algorithm 4 truncation bound and composite-modulus binomial update**: Lines 446–453 set
  $\ell = \max_i \lfloor E[i] / T[i] \rfloor$ instead of $1 + \max_i \lfloor E[i] / T[i] \rfloor$
  from line 338, omitting the final nonzero binomial term e.g. at $p = 3, e = 3, t = 2, a = 2,
  n = 6$ (`Nat.truncLen_off_by_one_counterexample`). Moreover, line 459 reduces
  $\mathrm{choose} \cdot (q - i)$ modulo $m$ before integer division by $v_{i+1}$, which can alter
  divisibility by $v_{i+1}$ and corrupt valuations at other primes of a composite modulus e.g. at
  $P = [2, 3], E = [1, 6], T = [1, 1], a = 5, n = 24$
  (`Nat.naiveAlg4Choose_composite_counterexample`).
  Tracking $\binom{q}{i}$ modulo the shrinking modulus $B_i = m / \gcd(m, i!)$ keeps every division
  exact and suffices to determine $\binom{q}{i} (a^\Phi - 1)^i \bmod m$ via Legendre's factorial
  valuation bound (`Nat.binomModulus_step_modEq`,
  `Nat.FactoredModulus.modulus_dvd_binomModulus_mul_pow`).
-/

@[expose] public section

open scoped Nat

namespace Papers.arxiv_2401_10497



/-! ## Canonical Factored Modulus -/

/-- Canonical prime-power factorization data representing a positive modulus
$m = \prod_{i=0}^{k-1} p_i^{e_i}$ with distinct primes $p_i$ and positive exponents $e_i \ge 1$. -/
@[ext]
structure Nat.FactoredModulus (k : ℕ) where
  /-- Distinct prime factors $p_i$ indexed by `Fin k`. -/
  primes : Fin k → ℕ
  /-- Positive prime-power exponents $e_i \ge 1$ indexed by `Fin k`. -/
  exps : Fin k → ℕ
  /-- Pairwise distinctness of the prime factors `primes`. -/
  injective_primes : Function.Injective primes
  /-- Primality of each `primes i`. -/
  prime_primes : ∀ i, (primes i).Prime
  /-- Positivity ($1 \le e_i$) of each exponent `exps i`. -/
  one_le_exps : ∀ i, 1 ≤ exps i


section Basic

variable {k : ℕ} (F : Nat.FactoredModulus k)

/-- The positive integer modulus $m = \prod_i p_i^{e_i}$ represented by `F`. -/
def Nat.FactoredModulus.modulus : ℕ :=
  ∏ i, F.primes i ^ F.exps i

theorem Nat.FactoredModulus.modulus_def : F.modulus = ∏ i, F.primes i ^ F.exps i :=
  rfl

/-- The submodulus $T = \prod_i p_i^{t_i}$ associated to exponent parameters `t : Fin k → ℕ`. -/
def Nat.FactoredModulus.subModulus (t : Fin k → ℕ) : ℕ :=
  ∏ i, F.primes i ^ t i

theorem Nat.FactoredModulus.subModulus_def (t : Fin k → ℕ) :
    F.subModulus t = ∏ i, F.primes i ^ t i :=
  rfl

/-- Explicit totient formula $\Phi = \prod_i p_i^{t_i - 1} (p_i - 1)$ for `F.subModulus t`
when $1 \le t_i$ for all $i$. -/
def Nat.FactoredModulus.subTotient (t : Fin k → ℕ) : ℕ :=
  ∏ i, F.primes i ^ (t i - 1) * (F.primes i - 1)

theorem Nat.FactoredModulus.subTotient_def (t : Fin k → ℕ) :
    F.subTotient t = ∏ i, F.primes i ^ (t i - 1) * (F.primes i - 1) :=
  rfl

/-- Truncated binomial series length $\ell = 1 + \max_i \lfloor e_i / t_i \rfloor$. -/
def Nat.FactoredModulus.truncLen (t : Fin k → ℕ) : ℕ :=
  1 + Finset.univ.sup (fun i ↦ F.exps i / t i)

theorem Nat.FactoredModulus.truncLen_def (t : Fin k → ℕ) :
    F.truncLen t = 1 + Finset.univ.sup (fun i ↦ F.exps i / t i) :=
  rfl

@[simp, grind =]
theorem Nat.FactoredModulus.subModulus_exps : F.subModulus F.exps = F.modulus :=
  rfl

/-- The modulus of any `FactoredModulus` is strictly positive. -/
theorem Nat.FactoredModulus.modulus_pos : 0 < F.modulus :=
  Finset.prod_pos fun i _ ↦ Nat.pow_pos (F.prime_primes i).pos

/-- Every `FactoredModulus` has a nonzero modulus, providing `NeZero F.modulus` for `ZMod`. -/
instance instNeZeroModulus : NeZero F.modulus :=
  ⟨F.modulus_pos.ne'⟩

/-- Every submodulus `F.subModulus t` is strictly positive. -/
theorem Nat.FactoredModulus.subModulus_pos (t : Fin k → ℕ) : 0 < F.subModulus t :=
  Finset.prod_pos fun i _ ↦ Nat.pow_pos (F.prime_primes i).pos

/-- Every submodulus `F.subModulus t` is nonzero. -/
instance instNeZeroSubModulus (t : Fin k → ℕ) : NeZero (F.subModulus t) :=
  ⟨(F.subModulus_pos t).ne'⟩

/-- Every `F.subTotient t` is strictly positive. -/
theorem Nat.FactoredModulus.subTotient_pos (t : Fin k → ℕ) : 0 < F.subTotient t := by
  refine Finset.prod_pos fun i _ ↦ ?_
  have hp := (F.prime_primes i).two_le
  exact Nat.mul_pos (Nat.pow_pos (by omega)) (by omega)

/-- Every `F.subTotient t` is nonzero. -/
instance instNeZeroSubTotient (t : Fin k → ℕ) : NeZero (F.subTotient t) :=
  ⟨(F.subTotient_pos t).ne'⟩

/-- The binomial truncation length `F.truncLen t` is always strictly positive. -/
theorem Nat.FactoredModulus.truncLen_pos (t : Fin k → ℕ) : 0 < F.truncLen t :=
  Nat.succ_pos'.trans_eq (Nat.add_comm _ 1)

/-- When `0 < k`, `F.modulus` is strictly greater than `1`. -/
theorem Nat.FactoredModulus.one_lt_modulus (hk : 0 < k) : 1 < F.modulus := by
  let i₀ : Fin k := ⟨0, hk⟩
  have hmem : i₀ ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ i₀
  have hdvd : F.primes i₀ ^ F.exps i₀ ∣ F.modulus := Finset.dvd_prod_of_mem _ hmem
  have hgt : 1 < F.primes i₀ ^ F.exps i₀ := by
    calc
      1 < F.primes i₀ ^ 1 := by simpa using (F.prime_primes i₀).one_lt
      _ ≤ F.primes i₀ ^ F.exps i₀ :=
        Nat.pow_le_pow_right (F.prime_primes i₀).pos (F.one_le_exps i₀)
  exact hgt.trans_le (Nat.le_of_dvd F.modulus_pos hdvd)

/-- Distinct indices in `F` give coprime primes. -/
theorem Nat.FactoredModulus.coprime_primes {i j : Fin k} (hij : i ≠ j) :
    Nat.Coprime (F.primes i) (F.primes j) := by
  rw [(F.prime_primes i).coprime_iff_not_dvd,
    Nat.prime_dvd_prime_iff_eq (F.prime_primes i) (F.prime_primes j)]
  exact F.injective_primes.ne hij

/-- The prime factors of `F.modulus` are precisely the image of `F.primes`. -/
@[simp]
theorem Nat.FactoredModulus.primeFactors_modulus :
    F.modulus.primeFactors = Finset.univ.image F.primes := by
  ext p
  simp only [Nat.mem_primeFactors, F.modulus_pos.ne', ne_eq, not_false_eq_true, and_true,
    Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨hp, hdvd⟩
    rw [modulus_def] at hdvd
    have hex : ∃ i ∈ (Finset.univ : Finset (Fin k)), p ∣ F.primes i ^ F.exps i := by
      have haux : ∀ s : Finset (Fin k),
          p ∣ ∏ i ∈ s, F.primes i ^ F.exps i → ∃ i ∈ s, p ∣ F.primes i ^ F.exps i := by
        intro s
        induction s using Finset.cons_induction with
        | empty =>
          intro h1
          exact (hp.not_dvd_one h1).elim
        | cons a s has ih =>
          rw [Finset.prod_cons, hp.dvd_mul]
          rintro (ha | hs)
          · exact ⟨a, Finset.mem_cons_self a s, ha⟩
          · rcases ih hs with ⟨b, hb, hpb⟩
            exact ⟨b, Finset.mem_cons.mpr (Or.inr hb), hpb⟩
      exact haux Finset.univ hdvd
    rcases hex with ⟨i, _, hi⟩
    exact ⟨i, ((Nat.prime_dvd_prime_iff_eq hp (F.prime_primes i)).mp (hp.dvd_of_dvd_pow hi)).symm⟩
  · rintro ⟨i, rfl⟩
    refine ⟨F.prime_primes i, ?_⟩
    exact dvd_trans (dvd_pow_self (F.primes i) (by have := F.one_le_exps i; omega))
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))

/-- The multiplicity of `F.primes i` in the prime factorization of `F.modulus` is `F.exps i`. -/
@[simp]
theorem Nat.FactoredModulus.factorization_modulus (i : Fin k) :
    F.modulus.factorization (F.primes i) = F.exps i := by
  rw [modulus_def, Nat.factorization_prod_apply fun j _ ↦
    pow_ne_zero _ (F.prime_primes j).ne_zero]
  have hterm : ∀ j : Fin k,
      (F.primes j ^ F.exps j).factorization (F.primes i) = if j = i then F.exps j else 0 := by
    intro j
    rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
    by_cases hji : j = i
    · subst hji
      simp [(F.prime_primes j).factorization_self]
    · have hne : F.primes i ≠ F.primes j := (F.injective_primes.ne hji).symm
      have hf0 : (F.primes j).factorization (F.primes i) = 0 :=
        Finsupp.notMem_support_iff.mp (by simp [(F.prime_primes j).primeFactors, hne])
      simp [hji, hf0]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  simp

/-- Euler's totient of `F.subModulus t` equals `F.subTotient t` whenever $1 \le t_i$ for all $i$. -/
theorem Nat.FactoredModulus.totient_subModulus {t : Fin k → ℕ} (ht : ∀ i, 1 ≤ t i) :
    (F.subModulus t).totient = F.subTotient t := by
  rw [subModulus_def, subTotient_def]
  have hprod : ∀ s : Finset (Fin k),
      (∏ i ∈ s, F.primes i ^ t i).totient =
        ∏ i ∈ s, F.primes i ^ (t i - 1) * (F.primes i - 1) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s has ih =>
      rw [Finset.prod_cons, Finset.prod_cons, Nat.totient_mul, ih,
        Nat.totient_prime_pow (F.prime_primes a) (ht a)]
      exact Nat.coprime_prod_right_iff.mpr fun b hb ↦
        (F.coprime_primes (ne_of_mem_of_not_mem hb has).symm).pow (t a) (t b)
  exact hprod Finset.univ

/-- When $t_i \le e_i$ for all $i$, `F.subModulus t` divides `F.modulus`. -/
theorem Nat.FactoredModulus.subModulus_dvd_modulus {t : Fin k → ℕ} (ht : ∀ i, t i ≤ F.exps i) :
    F.subModulus t ∣ F.modulus :=
  Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ Nat.pow_dvd_pow (F.primes i) (ht i)

/-- When $1 \le t_i$ for all $i$, `F.modulus` divides `(F.subModulus t) ^ (F.truncLen t)`. -/
theorem Nat.FactoredModulus.modulus_dvd_subModulus_pow_truncLen {t : Fin k → ℕ}
    (ht : ∀ i, 1 ≤ t i) :
    F.modulus ∣ F.subModulus t ^ F.truncLen t := by
  rw [modulus_def, subModulus_def, ← Finset.prod_pow]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun i _ ↦ ?_
  rw [← pow_mul]
  refine Nat.pow_dvd_pow (F.primes i) ?_
  have hsup : F.exps i / t i ≤ Finset.univ.sup (fun j ↦ F.exps j / t j) :=
    Finset.le_sup (f := fun j ↦ F.exps j / t j) (Finset.mem_univ i)
  have hlen : F.exps i / t i + 1 ≤ F.truncLen t := by
    rw [truncLen_def]
    omega
  have hdiv : F.exps i < t i * (F.exps i / t i + 1) := by
    have hmod : F.exps i % t i < t i := Nat.mod_lt _ (ht i)
    have heq : t i * (F.exps i / t i) + F.exps i % t i = F.exps i := Nat.div_add_mod _ _
    calc
      F.exps i = t i * (F.exps i / t i) + F.exps i % t i := heq.symm
      _ < t i * (F.exps i / t i) + t i := by omega
      _ = t i * (F.exps i / t i + 1) := by ring
  exact hdiv.le.trans (Nat.mul_le_mul_left (t i) hlen)

end Basic

/-- Canonical `FactoredModulus` constructed from any positive natural number `m` by enumerating
`m.primeFactors` in strictly increasing order together with `m.factorization`. -/
def Nat.FactoredModulus.ofPos {m : ℕ} (hm : 0 < m) : FactoredModulus m.primeFactors.card where
  primes i := (m.primeFactors.orderIsoOfFin rfl i : ℕ)
  exps i := m.factorization (m.primeFactors.orderIsoOfFin rfl i : ℕ)
  injective_primes := Subtype.val_injective.comp (m.primeFactors.orderIsoOfFin rfl).injective
  prime_primes i := Nat.prime_of_mem_primeFactors (m.primeFactors.orderIsoOfFin rfl i).2
  one_le_exps i := by
    have hp := (m.primeFactors.orderIsoOfFin rfl i).2
    exact (Nat.prime_of_mem_primeFactors hp).factorization_pos_of_dvd hm.ne'
      (Nat.dvd_of_mem_primeFactors hp)

/-- The canonical factorization `FactoredModulus.ofPos hm` multiplies back to `m`. -/
@[simp]
theorem Nat.FactoredModulus.modulus_ofPos {m : ℕ} (hm : 0 < m) : (ofPos hm).modulus = m := by
  rw [modulus_def]
  let e := (m.primeFactors.orderIsoOfFin rfl).toEquiv
  change (∏ i, (e i : ℕ) ^ m.factorization (e i : ℕ)) = m
  rw [Equiv.prod_comp e fun x : m.primeFactors ↦ (x : ℕ) ^ m.factorization (x : ℕ),
    Finset.prod_coe_sort m.primeFactors fun p ↦ p ^ m.factorization p]
  exact (Nat.prod_primeFactors_pow_factorization hm.ne').symm


/-- Concrete benchmark factorization $20 = 2^2 \cdot 5^1$. -/
def Nat.factoredTwenty : FactoredModulus 2 where
  primes := fun | 0 => 2 | 1 => 5
  exps := fun | 0 => 2 | 1 => 1
  injective_primes := by decide
  prime_primes := by decide
  one_le_exps := by decide

@[simp, grind =]
theorem Nat.modulus_factoredTwenty : factoredTwenty.modulus = 20 := by decide

/-- Concrete benchmark factorization $1331 = 11^3$. -/
def Nat.factoredElevenCubed : FactoredModulus 1 where
  primes := fun _ ↦ 11
  exps := fun _ ↦ 3
  injective_primes := by decide
  prime_primes := by decide
  one_le_exps := by decide

@[simp, grind =]
theorem Nat.modulus_factoredElevenCubed : factoredElevenCubed.modulus = 11 ^ 3 := by decide

/-- Concrete benchmark factorization $27 = 3^3$. -/
def Nat.factoredThreeCubed : FactoredModulus 1 where
  primes := fun _ ↦ 3
  exps := fun _ ↦ 3
  injective_primes := by decide
  prime_primes := by decide
  one_le_exps := by decide

@[simp, grind =]
theorem Nat.modulus_factoredThreeCubed : factoredThreeCubed.modulus = 27 := by decide

/-- Concrete benchmark composite factorization $1458 = 2^1 \cdot 3^6$. -/
def Nat.factoredComposite1458 : FactoredModulus 2 where
  primes := fun | 0 => 2 | 1 => 3
  exps := fun | 0 => 1 | 1 => 6
  injective_primes := by decide
  prime_primes := by decide
  one_le_exps := by decide

@[simp, grind =]
theorem Nat.modulus_factoredComposite1458 : factoredComposite1458.modulus = 1458 := by decide

/-! ## Inverse Pairs -/

private lemma Nat.prod_dvd_of_pairwise_coprime {α : Type*} {s : Finset α} {f : α → ℕ} {z : ℕ}
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ z) : (∏ i ∈ s, f i) ∣ z := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a r har ih =>
    rw [Finset.prod_cons]
    refine (Nat.coprime_prod_right_iff.mpr fun b hb ↦
      hcop a (Finset.mem_cons_self a r) b (Finset.mem_cons.mpr (Or.inr hb))
        (ne_of_mem_of_not_mem hb har).symm).mul_dvd_of_dvd_of_dvd
      (hdvd a (Finset.mem_cons_self a r))
      (ih (fun i hi j hj hij ↦ hcop i (Finset.mem_cons.mpr (Or.inr hi)) j
        (Finset.mem_cons.mpr (Or.inr hj)) hij)
        fun i hi ↦ hdvd i (Finset.mem_cons.mpr (Or.inr hi)))

/-- The `m`-supported prime-power part $v_a = \prod_{p \mid m} p^{\nu_p(a)}$ of `a` (with
`primePartOf m 0 = 0`). -/
def Nat.primePartOf (m a : ℕ) : ℕ :=
  if a = 0 then 0 else ∏ p ∈ m.primeFactors, p ^ padicValNat p a

theorem Nat.primePartOf_def (m a : ℕ) :
    Nat.primePartOf m a = if a = 0 then 0 else ∏ p ∈ m.primeFactors, p ^ padicValNat p a := rfl

@[simp, grind =]
theorem Nat.primePartOf_zero (m : ℕ) : Nat.primePartOf m 0 = 0 := rfl

theorem Nat.primePartOf_of_ne_zero (m : ℕ) {a : ℕ} (ha : a ≠ 0) :
    Nat.primePartOf m a = ∏ p ∈ m.primeFactors, p ^ padicValNat p a := by simp [primePartOf, ha]

@[simp, grind =]
theorem Nat.primePartOf_one (m : ℕ) : Nat.primePartOf m 1 = 1 := by
  rw [primePartOf_of_ne_zero m one_ne_zero]
  exact Finset.prod_eq_one fun p _ ↦ by rw [Nat.padicValNat_def, multiplicity_one_right, pow_zero]

/-- For every nonzero `a`, `Nat.primePartOf m a` is strictly positive. -/
theorem Nat.primePartOf_pos (m : ℕ) {a : ℕ} (ha : a ≠ 0) : 0 < Nat.primePartOf m a := by
  rw [primePartOf_of_ne_zero m ha]
  exact Finset.prod_pos fun p hp ↦ Nat.pow_pos (Nat.prime_of_mem_primeFactors hp).pos

/-- The prime-power part `Nat.primePartOf m a` always divides `a`. -/
theorem Nat.primePartOf_dvd (m a : ℕ) : Nat.primePartOf m a ∣ a := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  rw [primePartOf_of_ne_zero m ha]
  refine prod_dvd_of_pairwise_coprime (fun p hp q hq hpq ↦ ?_) (fun p _ ↦ ?_)
  · have hp' := Nat.prime_of_mem_primeFactors hp
    have hq' := Nat.prime_of_mem_primeFactors hq
    exact (hp'.coprime_iff_not_dvd.mpr fun hdvd ↦
      hpq ((Nat.prime_dvd_prime_iff_eq hp' hq').mp hdvd)).pow _ _
  · rw [Nat.padicValNat_def]
    exact pow_multiplicity_dvd p a

/-- Dividing a nonzero `a` by `m.primePartOf a` strips all prime factors of a nonzero modulus `m`,
yielding a quotient coprime to `m`. -/
theorem Nat.coprime_div_primePartOf {m a : ℕ} (hm : m ≠ 0) (ha : a ≠ 0) :
    Nat.Coprime (a / Nat.primePartOf m a) m := by
  have hdvd : Nat.primePartOf m a ∣ a := primePartOf_dvd m a
  have hvpos : 0 < Nat.primePartOf m a := primePartOf_pos m ha
  have hw_ne : a / Nat.primePartOf m a ≠ 0 := by
    intro h0
    have := Nat.div_mul_cancel hdvd
    rw [h0, zero_mul] at this
    exact ha this.symm
  refine Nat.coprime_of_dvd fun p hp hp_w hp_m ↦ ?_
  have hp_mem : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hp_m, hm⟩
  have hmul : (a / Nat.primePartOf m a) * Nat.primePartOf m a = a := Nat.div_mul_cancel hdvd
  have hfact_a := congrArg (fun x ↦ x.factorization p) hmul
  rw [Nat.factorization_mul hw_ne hvpos.ne', Finsupp.add_apply] at hfact_a
  have hfact_v : (Nat.primePartOf m a).factorization p = a.factorization p := by
    rw [primePartOf_of_ne_zero m ha,
      Nat.factorization_prod_apply fun q hq ↦
        pow_ne_zero _ (Nat.prime_of_mem_primeFactors hq).ne_zero]
    have hterm : ∀ q ∈ m.primeFactors,
        (q ^ padicValNat q a).factorization p = if q = p then padicValNat p a else 0 := by
      intro q hq
      have hq' := Nat.prime_of_mem_primeFactors hq
      rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
      by_cases hqp : q = p
      · subst hqp
        simp [hq'.factorization_self]
      · have hf0 : q.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by simp [hq'.primeFactors, Ne.symm hqp])
        simp [hqp, hf0]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' _ _ _, ite_eq_left_iff.mpr fun h ↦
      (h hp_mem).elim, Nat.padicValNat_def, ← Nat.factorization_def a hp]
  have hw_pos : 0 < (a / Nat.primePartOf m a).factorization p :=
    hp.factorization_pos_of_dvd hw_ne hp_w
  omega

/-- For `m ≠ 0` and `a ≠ 0`, `Nat.primePartOf m a = 1` if and only if `Nat.Coprime a m`. -/
theorem Nat.primePartOf_eq_one_iff {m a : ℕ} (hm : m ≠ 0) (ha : a ≠ 0) :
    Nat.primePartOf m a = 1 ↔ Nat.Coprime a m := by
  constructor
  · intro hv
    simpa [hv] using coprime_div_primePartOf hm ha
  · intro hcop
    rw [primePartOf_of_ne_zero m ha]
    refine Finset.prod_eq_one fun p hp ↦ ?_
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    have hp_m := Nat.dvd_of_mem_primeFactors hp
    have hnot_dvd : ¬ p ∣ a := fun hp_a ↦ by
      have hdvd1 : p ∣ 1 := hcop.gcd_eq_one ▸ Nat.dvd_gcd hp_a hp_m
      exact hp_prime.not_dvd_one hdvd1
    rw [Nat.padicValNat_def, Nat.multiplicity_eq_zero_iff.mpr (Or.inr (Or.inr hnot_dvd)), pow_zero]

/-- Uniqueness characterization of `m.primePartOf a`: for `m ≠ 0` and `a ≠ 0`, if `v ∣ a`,
`v ∣ m ^ s` for some `s`, and `Nat.Coprime (a / v) m`, then `m.primePartOf a = v`. -/
theorem Nat.primePartOf_eq_of_dvd_pow_coprime {m a v s : ℕ} (hm : m ≠ 0) (ha : a ≠ 0)
    (hva : v ∣ a) (hvm : v ∣ m ^ s) (hcop : Nat.Coprime (a / v) m) :
    Nat.primePartOf m a = v := by
  have hdvd_p : Nat.primePartOf m a ∣ a := primePartOf_dvd m a
  have hcop_p : Nat.Coprime (a / Nat.primePartOf m a) m := coprime_div_primePartOf hm ha
  have hv_cop_wp : Nat.Coprime v (a / Nat.primePartOf m a) :=
    (hcop_p.pow_right s).symm.coprime_dvd_left hvm
  have hp_cop_wv : Nat.Coprime (Nat.primePartOf m a) (a / v) := by
    rw [primePartOf_of_ne_zero m ha]
    refine Nat.coprime_prod_left_iff.mpr fun p hp ↦ ?_
    exact (hcop.symm.coprime_dvd_left (Nat.dvd_of_mem_primeFactors hp)).pow_left _
  have heq : v * (a / v) = Nat.primePartOf m a * (a / Nat.primePartOf m a) := by
    rw [Nat.mul_div_cancel' hva, Nat.mul_div_cancel' hdvd_p]
  have h1 : v ∣ Nat.primePartOf m a :=
    hv_cop_wp.dvd_of_dvd_mul_right ⟨a / v, heq.symm⟩
  have h2 : Nat.primePartOf m a ∣ v :=
    hp_cop_wv.dvd_of_dvd_mul_right ⟨a / Nat.primePartOf m a, heq⟩
  exact Nat.dvd_antisymm h2 h1

/-- The inverse pair $(u_a, v_a)$ of `a` modulo `m`: $(0, 0)$ when $a = 0$, and otherwise
$v_a = \prod_{p \mid m} p^{\nu_p(a)}$ and $u_a = ((a / v_a)^{-1} \bmod m)$. -/
def Nat.inversePair (m a : ℕ) : ℕ × ℕ :=
  if a = 0 then (0, 0)
  else (((((a / Nat.primePartOf m a : ℕ) : ZMod m)⁻¹).val), Nat.primePartOf m a)

theorem Nat.inversePair_def (m a : ℕ) :
    Nat.inversePair m a =
      if a = 0 then (0, 0)
      else (((((a / Nat.primePartOf m a : ℕ) : ZMod m)⁻¹).val), Nat.primePartOf m a) :=
  rfl

@[simp, grind =]
theorem Nat.inversePair_zero (m : ℕ) : Nat.inversePair m 0 = (0, 0) :=
  rfl

@[simp, grind =]
theorem Nat.inversePair_snd (m a : ℕ) : (Nat.inversePair m a).2 = Nat.primePartOf m a := by
  by_cases ha : a = 0 <;> simp [inversePair, ha]

theorem Nat.inversePair_fst_of_ne_zero (m : ℕ) {a : ℕ} (ha : a ≠ 0) :
    (Nat.inversePair m a).1 = (((a / Nat.primePartOf m a : ℕ) : ZMod m)⁻¹).val := by
  simp [inversePair, ha]

theorem Nat.inversePair_fst_of_coprime {m a : ℕ} (hm : m ≠ 0) (ha : a ≠ 0)
    (hcop : Nat.Coprime a m) :
    (Nat.inversePair m a).1 = ((a : ZMod m)⁻¹).val := by
  rw [inversePair_fst_of_ne_zero m ha, (primePartOf_eq_one_iff hm ha).mpr hcop, Nat.div_one]

/-- Fundamental congruence $a \cdot u_a \equiv v_a \pmod{m}$ for the inverse pair $(u_a, v_a)$
whenever $1 < m$. -/
theorem Nat.mul_inversePair_fst_eq_snd {m : ℕ} (hm : 1 < m) (a : ℕ) :
    (a : ZMod m) * ((Nat.inversePair m a).1 : ZMod m) = ((Nat.inversePair m a).2 : ZMod m) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have : NeZero m := ⟨by omega⟩
  rw [inversePair_fst_of_ne_zero m ha, inversePair_snd, ZMod.natCast_zmod_val]
  have hdvd : Nat.primePartOf m a ∣ a := primePartOf_dvd m a
  have hcop : Nat.Coprime (a / Nat.primePartOf m a) m := coprime_div_primePartOf (by omega) ha
  have ha_eq : (a : ZMod m) =
      (Nat.primePartOf m a : ZMod m) * ((a / Nat.primePartOf m a : ℕ) : ZMod m) := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' hdvd]
  rw [ha_eq, mul_assoc, ZMod.coe_mul_inv_eq_one _ hcop, mul_one]

/-- Recovering $a \equiv v_a \cdot u_a^{-1} \pmod{m}$ from its inverse pair $(u_a, v_a)$ whenever
$1 < m$. -/
theorem Nat.inversePair_snd_mul_fst_inv_eq {m : ℕ} (hm : 1 < m) (a : ℕ) :
    ((Nat.inversePair m a).2 : ZMod m) * ((Nat.inversePair m a).1 : ZMod m)⁻¹ = (a : ZMod m) := by
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  have : NeZero m := ⟨by omega⟩
  rw [inversePair_fst_of_ne_zero m ha, inversePair_snd, ZMod.natCast_zmod_val]
  have hdvd : Nat.primePartOf m a ∣ a := primePartOf_dvd m a
  have hcop : Nat.Coprime (a / Nat.primePartOf m a) m := coprime_div_primePartOf (by omega) ha
  let u : (ZMod m)ˣ := ZMod.unitOfCoprime (a / Nat.primePartOf m a) hcop
  have hu_inv : (((a / Nat.primePartOf m a : ℕ) : ZMod m)⁻¹)⁻¹ =
      ((a / Nat.primePartOf m a : ℕ) : ZMod m) := by
    have h1 : ((a / Nat.primePartOf m a : ℕ) : ZMod m) = (u : ZMod m) := rfl
    rw [h1, ZMod.inv_coe_unit, ZMod.inv_coe_unit, inv_inv]
  rw [hu_inv, ← Nat.cast_mul, Nat.mul_div_cancel' hdvd]

/-- For $1 < m$, the inverse pair of $1$ modulo $m$ is $(1, 1)$. -/
@[simp, grind =]
theorem Nat.inversePair_one {m : ℕ} (hm : 1 < m) : Nat.inversePair m 1 = (1, 1) := by
  have : Fact (1 < m) := ⟨hm⟩
  rw [Prod.ext_iff, inversePair_fst_of_ne_zero m one_ne_zero, inversePair_snd,
    primePartOf_one, Nat.div_one, Nat.cast_one]
  have h1 : (1 : ZMod m)⁻¹ = 1 := ZMod.inv_eq_of_mul_eq_one m 1 1 (mul_one 1)
  rw [h1, ZMod.val_one]
  exact ⟨rfl, rfl⟩

private lemma Nat.inversePair_eq_of_witness {m a u v : ℕ} [NeZero m] (ha : a ≠ 0) (hu : u < m)
    (hva : v ∣ a) (hvm : v ∣ m ^ 2) (hcop : Nat.Coprime (a / v) m)
    (hmul : (a / v) * u % m = 1 % m) :
    Nat.inversePair m a = (u, v) := by
  have hv : Nat.primePartOf m a = v :=
    primePartOf_eq_of_dvd_pow_coprime (NeZero.ne m) ha hva hvm hcop
  rw [Prod.ext_iff, inversePair_fst_of_ne_zero m ha, inversePair_snd, hv]
  refine ⟨?_, rfl⟩
  have h1 : ((a / v : ℕ) : ZMod m) * (u : ZMod m) = 1 := by
    rw [← Nat.cast_mul, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
    exact hmul
  rw [ZMod.inv_eq_of_mul_eq_one m ((a / v : ℕ) : ZMod m) (u : ZMod m) h1, ZMod.val_cast_of_lt hu]

/-- Worked benchmark for $a = 12$ modulo $m = 20 = 2^2 \cdot 5^1$: the inverse pair is $(7, 4)$
and $4 \cdot 7^{-1} \equiv 12 \pmod{20}$. -/
theorem Nat.inversePair_twenty_twelve :
    Nat.inversePair factoredTwenty.modulus 12 = (7, 4) ∧
      Nat.inversePair 20 12 = (7, 4) ∧
      (4 : ZMod 20) * (7 : ZMod 20)⁻¹ = 12 := by
  have h20 : Nat.inversePair 20 12 = (7, 4) :=
    inversePair_eq_of_witness (by omega) (by omega) (by norm_num) (by norm_num)
      (by decide) (by norm_num)
  have h7 : (7 : ZMod 20)⁻¹ = 3 := ZMod.inv_eq_of_mul_eq_one 20 7 3 (by decide)
  rw [modulus_factoredTwenty, h7]
  exact ⟨h20, h20, by decide⟩


/-! ## Recursive Modular Inverses and Inverse Pairs -/


/-- Recursive modular inversion identity: for any $m, a \in \mathbb{N}$ with $2 \le a$, if all
integers in $\{1, \dots, a\}$ are units in `ZMod m`, then
$a^{-1} = -(m \bmod a)^{-1} \cdot \lfloor m / a \rfloor$ in `ZMod m`. -/
theorem ZMod.inv_eq_neg_mod_inv_mul_div {m a : ℕ} (ha : 2 ≤ a)
    (hu : ∀ i ∈ Finset.Icc 1 a, IsUnit (i : ZMod m)) :
    (a : ZMod m)⁻¹ = -((m % a : ℕ) : ZMod m)⁻¹ * ((m / a : ℕ) : ZMod m) := by
  rcases m with _ | _ | m'
  · exfalso
    have h2 : IsUnit ((2 : ℕ) : ZMod 0) := hu 2 (Finset.mem_Icc.mpr ⟨by omega, ha⟩)
    have hcop : Nat.Coprime 2 0 := (ZMod.isUnit_iff_coprime 2 0).mp h2
    simp at hcop
  · have : Subsingleton (ZMod (0 + 1)) := ZMod.subsingleton_iff.mpr rfl
    exact Subsingleton.elim _ _
  · set m := m' + 2
    have ha_unit : IsUnit (a : ZMod m) := hu a (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)
    have ha_cop : Nat.Coprime a m := (ZMod.isUnit_iff_coprime a m).mp ha_unit
    have hr_ne : m % a ≠ 0 := by
      intro hr0
      have hdvd : a ∣ m := Nat.dvd_of_mod_eq_zero hr0
      have hgcd : a.gcd m = a := Nat.gcd_eq_left hdvd
      rw [ha_cop.gcd_eq_one] at hgcd
      omega
    have hr_lt : m % a < a := Nat.mod_lt m (by omega)
    have hr_unit : IsUnit ((m % a : ℕ) : ZMod m) :=
      hu (m % a) (Finset.mem_Icc.mpr ⟨by omega, hr_lt.le⟩)
    have hdiv_mod : (a : ZMod m) * ((m / a : ℕ) : ZMod m) + ((m % a : ℕ) : ZMod m) = 0 := by
      rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod, ZMod.natCast_self]
    have haq : (a : ZMod m) * ((m / a : ℕ) : ZMod m) = -((m % a : ℕ) : ZMod m) :=
      eq_neg_of_add_eq_zero_left hdiv_mod
    refine ZMod.inv_eq_of_mul_eq_one m (a : ZMod m)
      (-((m % a : ℕ) : ZMod m)⁻¹ * ((m / a : ℕ) : ZMod m)) ?_
    calc
      (a : ZMod m) * (-((m % a : ℕ) : ZMod m)⁻¹ * ((m / a : ℕ) : ZMod m))
        = -((m % a : ℕ) : ZMod m)⁻¹ * ((a : ZMod m) * ((m / a : ℕ) : ZMod m)) := by ring
      _ = -((m % a : ℕ) : ZMod m)⁻¹ * (-((m % a : ℕ) : ZMod m)) := by rw [haq]
      _ = ((m % a : ℕ) : ZMod m)⁻¹ * ((m % a : ℕ) : ZMod m) := by ring
      _ = 1 := ZMod.inv_mul_of_unit _ hr_unit

/-- Sharpness of $2 \le a$ in recursive modular inversion: at $a = 1$ with $2 \le m$, every
integer in $\{1, \dots, 1\}$ is a unit in `ZMod m`, yet $\lfloor m / 1 \rfloor = m \equiv 0
\pmod{m}$, so $-x \cdot \lfloor m / 1 \rfloor \ne 1^{-1}$ in `ZMod m` for every `x : ZMod m`
(regardless of how $0^{-1}$ is totalized). -/
theorem ZMod.inv_one_neg_mod_counterexample {m : ℕ} (hm : 2 ≤ m) :
    (∀ i ∈ Finset.Icc (1 : ℕ) 1, IsUnit (i : ZMod m)) ∧
      ∀ x : ZMod m, -x * ((m / 1 : ℕ) : ZMod m) ≠ ((1 : ℕ) : ZMod m)⁻¹ := by
  refine ⟨fun i hi ↦ ?_, fun x ↦ ?_⟩
  · rw [Finset.mem_Icc] at hi
    obtain rfl : i = 1 := by omega
    simp
  · have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr (by omega)
    have h1 : (1 : ZMod m)⁻¹ = 1 := ZMod.inv_eq_of_mul_eq_one m 1 1 (mul_one 1)
    rw [Nat.div_one, ZMod.natCast_self, mul_zero, Nat.cast_one, h1]
    exact zero_ne_one



/-- When $1 < m$, $\gcd(n, m) = 1$, and $\gcd(m \bmod n, m) = 1$, the first component of the
inverse pair of $n$ modulo $m$ satisfies the direct division-algorithm recurrence
$u_n \equiv -\lfloor m / n \rfloor \cdot u_{m \bmod n} \pmod{m}$. -/
theorem Nat.inversePair_rec_of_coprime_mod {m n : ℕ} (hm : 1 < m) (hcop : Nat.Coprime n m)
    (hmod : Nat.Coprime (m % n) m) :
    (Nat.inversePair m n).1 =
      ((-(m / n : ℤ) * ((Nat.inversePair m (m % n)).1 : ℤ) : ZMod m)).val := by
  have : NeZero m := ⟨by omega⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [Nat.mod_zero, Nat.coprime_self] at hmod
    omega
  have hr0 : m % n ≠ 0 := by
    intro hr
    rw [hr, Nat.coprime_zero_left] at hmod
    omega
  rw [inversePair_fst_of_coprime (by omega) hn0 hcop,
    inversePair_fst_of_coprime (by omega) hr0 hmod]
  have hdiv_mod : (n : ZMod m) * ((m / n : ℕ) : ZMod m) + ((m % n : ℕ) : ZMod m) = 0 := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod, ZMod.natCast_self]
  have hnq : (n : ZMod m) * ((m / n : ℕ) : ZMod m) = -((m % n : ℕ) : ZMod m) :=
    eq_neg_of_add_eq_zero_left hdiv_mod
  have hinv :
      (n : ZMod m)⁻¹ = (-(m / n : ℤ) * ((((m % n : ℕ) : ZMod m)⁻¹.val) : ℤ) : ZMod m) := by
    push_cast
    rw [ZMod.natCast_zmod_val, ← Int.natCast_ediv, Int.cast_natCast]
    refine ZMod.inv_eq_of_mul_eq_one m (n : ZMod m)
      (-((m / n : ℕ) : ZMod m) * ((m % n : ℕ) : ZMod m)⁻¹) ?_
    calc
      (n : ZMod m) * (-((m / n : ℕ) : ZMod m) * ((m % n : ℕ) : ZMod m)⁻¹)
        = -((n : ZMod m) * ((m / n : ℕ) : ZMod m)) * ((m % n : ℕ) : ZMod m)⁻¹ := by ring
      _ = ((m % n : ℕ) : ZMod m) * ((m % n : ℕ) : ZMod m)⁻¹ := by rw [hnq, neg_neg]
      _ = 1 := ZMod.coe_mul_inv_eq_one (m % n) hmod
  rw [hinv]

/-- For a prime modulus $m$, $\gcd(m \bmod n, m) = 1$ holds automatically for every $2 \le n < m$,
so the inverse-pair recurrence holds unconditionally. -/
theorem Nat.inversePair_rec_of_prime {m n : ℕ} (hp : m.Prime) (hn : 2 ≤ n) (hnm : n < m) :
    (Nat.inversePair m n).1 =
      ((-(m / n : ℤ) * ((Nat.inversePair m (m % n)).1 : ℤ) : ZMod m)).val := by
  have hcop : Nat.Coprime n m :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by omega) hnm)).symm
  have hr_pos : 0 < m % n := by
    refine Nat.pos_of_ne_zero fun hr0 ↦ ?_
    rcases (hp.dvd_iff_eq (by omega)).mp (Nat.dvd_of_mod_eq_zero hr0) with rfl
    omega
  have hr_lt : m % n < m := (Nat.mod_lt m (by omega)).trans hnm
  have hmod : Nat.Coprime (m % n) m :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr_pos hr_lt)).symm
  exact inversePair_rec_of_coprime_mod hp.one_lt hcop hmod

/-- When $1 < v_n$, the first component of the inverse pair of $n$ modulo $m$ reduces directly to
that of the strictly smaller positive integer $n / v_n$. -/
theorem Nat.inversePair_rec_of_one_lt_primePartOf {m n : ℕ} (hv : 1 < Nat.primePartOf m n) :
    (Nat.inversePair m n).1 = (Nat.inversePair m (n / Nat.primePartOf m n)).1 ∧
      1 ≤ n / Nat.primePartOf m n ∧ n / Nat.primePartOf m n < n := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hv
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [primePartOf_of_ne_zero 0 hn0, Nat.primeFactors_zero, Finset.prod_empty] at hv
    omega
  have hdvd : Nat.primePartOf m n ∣ n := primePartOf_dvd m n
  have hw_pos : 0 < n / Nat.primePartOf m n :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdvd) (by omega)
  have hw_lt : n / Nat.primePartOf m n < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn0) hv
  have hw_cop : Nat.Coprime (n / Nat.primePartOf m n) m := coprime_div_primePartOf hm0 hn0
  rw [inversePair_fst_of_ne_zero m hn0,
    inversePair_fst_of_coprime hm0 hw_pos.ne' hw_cop]
  exact ⟨rfl, hw_pos, hw_lt⟩

/-- Prime-power counterexample ($m = 27 = 3^3$, $n = 8$) to the unlifted inverse-pair recurrence:
$\gcd(8, 27) = 1$ and $u_8 = 17$, whereas $27 \bmod 8 = 3$ has $v_3 = 3, u_3 = 1$, so the signed
formula gives $26 \not\equiv 17 \pmod{27}$ and the unsigned pseudocode formula gives
$8 \not\equiv 17 \pmod{27}$. -/
theorem Nat.inversePair_rec_counterexample_twenty_seven :
    Nat.Coprime 8 27 ∧
      (Nat.inversePair 27 8).1 = 17 ∧
      ((((-(27 / 8 : ℤ) / (Nat.primePartOf 27 (27 % 8) : ℤ)) *
        ((Nat.inversePair 27 (27 % 8)).1 : ℤ) : ℤ) : ZMod 27)).val = 26 ∧
      ((Nat.inversePair 27 (27 % 8)).1 *
        ((27 - 27 / 8) / (Nat.primePartOf 27 (27 % 8)))) % 27 = 8 ∧
      (Nat.inversePair 27 8).1 ≠ 26 ∧
      (Nat.inversePair 27 8).1 ≠ 8 := by
  have h8 : Nat.inversePair 27 8 = (17, 1) :=
    inversePair_eq_of_witness (by omega) (by omega) (by norm_num) (by norm_num)
      (by decide) (by norm_num)
  have h3 : Nat.inversePair 27 3 = (1, 3) :=
    inversePair_eq_of_witness (by omega) (by omega) (by norm_num) (by norm_num)
      (by decide) (by norm_num)
  have hv3 : Nat.primePartOf 27 3 = 3 :=
    primePartOf_eq_of_dvd_pow_coprime (by omega) (by omega) (by norm_num) (s := 1)
      (by norm_num) (by decide)
  have hr : 27 % 8 = 3 := by norm_num
  rw [hr, h8, h3, hv3]
  decide

/-- Composite-modulus counterexample ($m = 26 = 2 \cdot 13$, $n = 11$) to the unlifted inverse-pair
recurrence: $\gcd(11, 26) = 1$ and $u_{11} = 19$, whereas $26 \bmod 11 = 4$ has $v_4 = 4$ which
does not divide $\lfloor 26 / 11 \rfloor = 2$, and the pseudocode formula yields $6 \ne 19$. -/
theorem Nat.inversePair_rec_counterexample_twenty_six :
    Nat.Coprime 11 26 ∧
      (Nat.inversePair 26 11).1 = 19 ∧
      ¬ (Nat.primePartOf 26 (26 % 11) ∣ 26 / 11) ∧
      ((Nat.inversePair 26 (26 % 11)).1 *
        ((26 - 26 / 11) / (Nat.inversePair 26 (26 % 11)).2)) % 26 = 6 ∧
      (Nat.inversePair 26 11).1 ≠ 6 := by
  have h11 : Nat.inversePair 26 11 = (19, 1) :=
    inversePair_eq_of_witness (by omega) (by omega) (by norm_num) (by norm_num)
      (by decide) (by norm_num)
  have h4 : Nat.inversePair 26 4 = (1, 4) :=
    inversePair_eq_of_witness (by omega) (by omega) (by norm_num) (by norm_num)
      (by decide) (by norm_num)
  have hv4 : Nat.primePartOf 26 4 = 4 :=
    primePartOf_eq_of_dvd_pow_coprime (by omega) (by omega) (by norm_num) (s := 2)
      (by norm_num) (by decide)
  have hr : 26 % 11 = 4 := by norm_num
  rw [hr, h11, h4, hv4]
  decide

/-- One-step Hensel-repaired $O(1)$ recurrence for inverse pairs modulo any prime power $p^e$:
for prime $p$ and $2 \le n < p^e$ with $\gcd(n, p) = 1$, writing $q = \lfloor p^e / n \rfloor$ and
$r = p^e \bmod n$, the prime-power part $v_r = p^{\nu_p(r)}$ divides $q$, satisfies
$2 \nu_p(r) < e$ (since $p^e = q n + r > v_r^2$), and one quadratic Newton step
$x_0 (2 - n x_0) \bmod p^e$ from $x_0 = -(q / v_r) u_r$ recovers $u_n$ modulo $p^e$. -/
theorem Nat.inversePair_prime_pow_hensel_rec {p e n : ℕ} (hp : p.Prime) (hn2 : 2 ≤ n)
    (hn_lt : n < p ^ e) (hcop : Nat.Coprime n p) :
    let q := p ^ e / n
    let r := p ^ e % n
    let vr := Nat.primePartOf (p ^ e) r
    let ur := (Nat.inversePair (p ^ e) r).1
    let x₀ : ZMod (p ^ e) := -((q / vr : ℕ) : ZMod (p ^ e)) * (ur : ZMod (p ^ e))
    vr ∣ q ∧ 2 * padicValNat p r < e ∧
      (x₀ * (2 - (n : ZMod (p ^ e)) * x₀)).val = (Nat.inversePair (p ^ e) n).1 := by
  have he_ne : e ≠ 0 := by rintro rfl; simp at hn_lt; omega
  have hpe_gt : 1 < p ^ e := by omega
  have : NeZero (p ^ e) := ⟨by omega⟩
  set q := p ^ e / n; set r := p ^ e % n
  set vr := Nat.primePartOf (p ^ e) r; set ur := (Nat.inversePair (p ^ e) r).1
  set k := padicValNat p r
  have hcop_pe : Nat.Coprime n (p ^ e) := hcop.pow_right e
  have hr_ne : r ≠ 0 := by
    intro hr0
    have h1 : n ∣ 1 := hcop_pe.gcd_eq_one ▸ Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mod_eq_zero hr0)
    have hle1 : n ≤ 1 := Nat.le_of_dvd zero_lt_one h1
    omega
  have hr_pos : 0 < r := Nat.pos_of_ne_zero hr_ne
  have hq_pos : 0 < q := Nat.div_pos hn_lt.le (by omega)
  have hpf : (p ^ e).primeFactors = {p} := by rw [Nat.primeFactors_pow p he_ne, hp.primeFactors]
  have hvr_eq : vr = p ^ k := by
    change Nat.primePartOf (p ^ e) r = p ^ k
    rw [primePartOf_of_ne_zero _ hr_ne, hpf, Finset.prod_singleton]
  have hvr_pos : 0 < vr := hvr_eq ▸ Nat.pow_pos hp.pos
  have hvr_dvd_r : vr ∣ r := primePartOf_dvd (p ^ e) r
  have hvr_lt_n : vr < n :=
    (Nat.le_of_dvd hr_pos hvr_dvd_r).trans_lt (Nat.mod_lt (p ^ e) (by omega))
  have hk_lt_e : k < e :=
    (Nat.pow_lt_pow_iff_right hp.one_lt).mp (hvr_eq.symm ▸ hvr_lt_n.trans hn_lt)
  have hvr_dvd_pe : vr ∣ p ^ e := hvr_eq ▸ Nat.pow_dvd_pow p hk_lt_e.le
  have hdiv_mod : q * n + r = p ^ e := by simpa [q, r, Nat.mul_comm] using Nat.div_add_mod (p ^ e) n
  have hvr_dvd_qn : vr ∣ q * n := (Nat.dvd_add_iff_left hvr_dvd_r).mpr (hdiv_mod.symm ▸ hvr_dvd_pe)
  have hvr_cop_n : Nat.Coprime vr n := hvr_eq ▸ hcop.symm.pow_left k
  have hvr_dvd_q : vr ∣ q := hvr_cop_n.dvd_of_dvd_mul_right hvr_dvd_qn
  have hvr_le_q : vr ≤ q := Nat.le_of_dvd hq_pos hvr_dvd_q
  have h2k_lt_e : 2 * k < e := by
    refine (Nat.pow_lt_pow_iff_right hp.one_lt).mp ?_
    calc
      p ^ (2 * k) = vr * vr := by rw [two_mul, pow_add, hvr_eq]
      _ ≤ q * n := Nat.mul_le_mul hvr_le_q hvr_lt_n.le
      _ < p ^ e := hdiv_mod ▸ Nat.lt_add_of_pos_right hr_pos
  refine ⟨hvr_dvd_q, h2k_lt_e, ?_⟩
  set w := r / vr; set q' := q / vr
  have hw_cop : Nat.Coprime w (p ^ e) := coprime_div_primePartOf (by omega) hr_ne
  have hur_eq : ur = ((w : ZMod (p ^ e))⁻¹).val := inversePair_fst_of_ne_zero (p ^ e) hr_ne
  have hw_mul_ur : (w : ZMod (p ^ e)) * (ur : ZMod (p ^ e)) = 1 := by
    rw [hur_eq, ZMod.natCast_zmod_val, ZMod.coe_mul_inv_eq_one w hw_cop]
  have h_reduced : q' * n + w = p ^ (e - k) := by
    refine Nat.eq_of_mul_eq_mul_left hvr_pos ?_
    calc
      vr * (q' * n + w) = (vr * q') * n + vr * w := by ring
      _ = p ^ e := by rw [Nat.mul_div_cancel' hvr_dvd_q, Nat.mul_div_cancel' hvr_dvd_r, hdiv_mod]
      _ = vr * p ^ (e - k) := by rw [hvr_eq, ← pow_add, Nat.add_sub_cancel' hk_lt_e.le]
  set x₀ : ZMod (p ^ e) := -((q' : ℕ) : ZMod (p ^ e)) * (ur : ZMod (p ^ e))
  have h_err : 1 - (n : ZMod (p ^ e)) * x₀ =
      ((p ^ (e - k) : ℕ) : ZMod (p ^ e)) * (ur : ZMod (p ^ e)) := by
    have hcast := congrArg (fun m : ℕ ↦ (m : ZMod (p ^ e)) * (ur : ZMod (p ^ e))) h_reduced.symm
    rw [Nat.cast_add, Nat.cast_mul] at hcast
    calc
      1 - (n : ZMod (p ^ e)) * x₀
        = ((q' : ZMod (p ^ e)) * (n : ZMod (p ^ e)) + (w : ZMod (p ^ e))) *
            (ur : ZMod (p ^ e)) := by rw [← hw_mul_ur]; ring
      _ = ((p ^ (e - k) : ℕ) : ZMod (p ^ e)) * (ur : ZMod (p ^ e)) := hcast.symm
  have h_sq_zero : (1 - (n : ZMod (p ^ e)) * x₀) ^ 2 = 0 := by
    rw [h_err, mul_pow, ← Nat.cast_pow, ← pow_mul]
    rw [(ZMod.natCast_eq_zero_iff _ _).mpr (Nat.pow_dvd_pow p (by omega)), zero_mul]
  have h_newton_mul : (n : ZMod (p ^ e)) * (x₀ * (2 - (n : ZMod (p ^ e)) * x₀)) = 1 := by
    have h_ident : 1 - (n : ZMod (p ^ e)) * (x₀ * (2 - (n : ZMod (p ^ e)) * x₀)) =
        (1 - (n : ZMod (p ^ e)) * x₀) ^ 2 := by ring
    exact (sub_eq_zero.mp (h_sq_zero ▸ h_ident)).symm
  rw [inversePair_fst_of_coprime (by omega) (by omega) hcop_pe,
    ZMod.inv_eq_of_mul_eq_one (p ^ e) (n : ZMod (p ^ e)) _ h_newton_mul]

/-! ## Shrinking-Modulus Binomial Reduction and Truncated Binomial Exponentiation -/

/-- Shrinking modulus sequence $B_0 = m$ and $B_{i+1} = B_i / \gcd(B_i, i + 1)$ used to compute
binomial coefficients $\binom{q}{i} \bmod B_i$ across composite moduli using exact divisions. -/
def Nat.binomModulus (m : ℕ) : ℕ → ℕ
  | 0 => m
  | i + 1 => binomModulus m i / (binomModulus m i).gcd (i + 1)

@[simp, grind =]
theorem Nat.binomModulus_zero (m : ℕ) : Nat.binomModulus m 0 = m := rfl

@[simp, grind =]
theorem Nat.binomModulus_succ (m i : ℕ) :
    Nat.binomModulus m (i + 1) = Nat.binomModulus m i / (Nat.binomModulus m i).gcd (i + 1) := rfl

/-- Every `Nat.binomModulus m i` divides `m`. -/
theorem Nat.binomModulus_dvd (m i : ℕ) : Nat.binomModulus m i ∣ m := by
  induction i with
  | zero => exact dvd_rfl
  | succ i ih => exact dvd_trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left _ _)) ih

/-- When `0 < m`, every `Nat.binomModulus m i` is strictly positive. -/
theorem Nat.binomModulus_pos {m : ℕ} (hm : 0 < m) (i : ℕ) : 0 < Nat.binomModulus m i := by
  induction i with
  | zero => exact hm
  | succ i ih =>
    exact Nat.div_pos (Nat.le_of_dvd ih (Nat.gcd_dvd_left _ _)) (Nat.gcd_pos_of_pos_left _ ih)

private lemma Nat.div_gcd_div_gcd_eq_div_gcd_mul {m a b : ℕ} (hm : 0 < m) :
    (m / m.gcd a) / (m / m.gcd a).gcd b = m / m.gcd (a * b) := by
  set d := m.gcd a
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left a hm
  have hd_m : d ∣ m := Nat.gcd_dvd_left m a
  have hd_a : d ∣ a := Nat.gcd_dvd_right m a
  have hcop : Nat.Coprime (m / d) (a / d) := Nat.coprime_div_gcd_div_gcd hd_pos
  have hgcd_mul : m.gcd (a * b) = d * (m / d).gcd b := by
    conv_lhs => rw [← Nat.mul_div_cancel' hd_m, ← Nat.mul_div_cancel' hd_a, mul_assoc]
    rw [Nat.gcd_mul_left, Nat.gcd_comm, hcop.symm.gcd_mul_left_cancel b, Nat.gcd_comm]
  rw [hgcd_mul, ← Nat.div_div_eq_div_mul]

/-- Closed-form characterization $B_i = m / \gcd(m, i!)$ for `0 < m`. -/
theorem Nat.binomModulus_eq_div_gcd_factorial {m : ℕ} (hm : 0 < m) (i : ℕ) :
    Nat.binomModulus m i = m / m.gcd (i !) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [binomModulus_succ, ih, div_gcd_div_gcd_eq_div_gcd_mul hm,
      Nat.factorial_succ, mul_comm]

/-- After cancelling $d = \gcd(B_i, i + 1)$, the reduced denominator $(i + 1) / d$ is coprime to
the next modulus $B_{i+1} = B_i / d$. -/
theorem Nat.coprime_div_gcd_binomModulus_succ {m : ℕ} (hm : 0 < m) (i : ℕ) :
    Nat.Coprime ((i + 1) / (Nat.binomModulus m i).gcd (i + 1)) (Nat.binomModulus m (i + 1)) := by
  rw [binomModulus_succ]
  have hd_pos : 0 < (Nat.binomModulus m i).gcd (i + 1) :=
    Nat.gcd_pos_of_pos_left _ (binomModulus_pos hm i)
  exact (Nat.coprime_div_gcd_div_gcd hd_pos).symm

/-- Exact modular binomial transition step: if $C \equiv \binom{q}{i} \pmod{B_i}$, then
$X = (C \cdot ((q \bmod B_i + B_i - i \bmod B_i) \bmod B_i)) \bmod B_i$ is divisible by
$d = \gcd(B_i, i + 1)$ and $(X / d) \cdot w^{-1} \bmod B_{i+1} \equiv \binom{q}{i+1}
\pmod{B_{i+1}}$ for all $q, i \in \mathbb{N}$ (including $i \ge q$). -/
theorem Nat.binomModulus_step_modEq {m : ℕ} (hm : 0 < m) {q i C : ℕ}
    (hC : C ≡ q.choose i [MOD Nat.binomModulus m i]) :
    let B := Nat.binomModulus m i
    let d := B.gcd (i + 1)
    let B' := Nat.binomModulus m (i + 1)
    let w := (i + 1) / d
    let X := (C * ((q % B + B - i % B) % B)) % B
    d ∣ X ∧ ((X / d) * (((w : ZMod B')⁻¹).val)) % B' ≡ q.choose (i + 1) [MOD B'] := by
  set B := Nat.binomModulus m i
  set d := B.gcd (i + 1)
  set B' := Nat.binomModulus m (i + 1)
  set w := (i + 1) / d
  set X := (C * ((q % B + B - i % B) % B)) % B
  have hB_pos : 0 < B := binomModulus_pos hm i
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left _ hB_pos
  have hi_mod_lt : i % B < B := Nat.mod_lt i hB_pos
  have hX_zmod : (X : ZMod B) = ((q.choose (i + 1) * (i + 1) : ℕ) : ZMod B) := by
    have hsub_cast : (((q % B + B - i % B : ℕ) : ZMod B)) = (q : ZMod B) - (i : ZMod B) := by
      rw [Nat.cast_sub (by omega)]
      simp
    have hC_cast : (C : ZMod B) = (q.choose i : ZMod B) :=
      (ZMod.natCast_eq_natCast_iff C (q.choose i) B).mpr hC
    have hX_lhs : (X : ZMod B) = (q.choose i : ZMod B) * ((q : ZMod B) - (i : ZMod B)) := by
      dsimp [X]
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, hC_cast, hsub_cast]
    rw [hX_lhs]
    by_cases hiq : i ≤ q
    · rw [← Nat.cast_sub hiq, ← Nat.cast_mul, ← Nat.choose_succ_right_eq]
    · have hchoose_i : q.choose i = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hchoose_succ : q.choose (i + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hchoose_i, hchoose_succ]
  have hX_modEq : X ≡ q.choose (i + 1) * (i + 1) [MOD B] :=
    (ZMod.natCast_eq_natCast_iff X (q.choose (i + 1) * (i + 1)) B).mp hX_zmod
  have hd_dvd_B : d ∣ B := Nat.gcd_dvd_left B (i + 1)
  have hd_dvd_succ : d ∣ i + 1 := Nat.gcd_dvd_right B (i + 1)
  have hd_dvd_X : d ∣ X := by
    have hmod_d : X ≡ q.choose (i + 1) * (i + 1) [MOD d] := hX_modEq.of_dvd hd_dvd_B
    have hrhs_zero : q.choose (i + 1) * (i + 1) ≡ 0 [MOD d] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd_dvd_succ _)
    exact Nat.modEq_zero_iff_dvd.mp (hmod_d.trans hrhs_zero)
  refine ⟨hd_dvd_X, ?_⟩
  have hB_eq : d * B' = B := Nat.mul_div_cancel' hd_dvd_B
  have hsucc_eq : d * w = i + 1 := Nat.mul_div_cancel' hd_dvd_succ
  have hX_eq : d * (X / d) = X := Nat.mul_div_cancel' hd_dvd_X
  have hdiv_modEq : X / d ≡ q.choose (i + 1) * w [MOD B'] := by
    refine Nat.ModEq.mul_left_cancel' hd_pos.ne' ?_
    have hmul_eq : d * (q.choose (i + 1) * w) = q.choose (i + 1) * (i + 1) := by
      calc
        d * (q.choose (i + 1) * w) = q.choose (i + 1) * (d * w) := by ring
        _ = q.choose (i + 1) * (i + 1) := by rw [hsucc_eq]
    rwa [hX_eq, hmul_eq, hB_eq]
  have hw_cop : Nat.Coprime w B' := coprime_div_gcd_binomModulus_succ hm i
  have hprod_zmod :
      (((X / d) * (((w : ZMod B')⁻¹).val) : ℕ) : ZMod B') = (q.choose (i + 1) : ZMod B') := by
    have hdiv_zmod : ((X / d : ℕ) : ZMod B') = ((q.choose (i + 1) * w : ℕ) : ZMod B') :=
      (ZMod.natCast_eq_natCast_iff _ _ B').mpr hdiv_modEq
    push_cast at hdiv_zmod ⊢
    rw [hdiv_zmod, mul_assoc, ZMod.mul_val_inv hw_cop, mul_one]
  exact (Nat.mod_modEq _ B').trans ((ZMod.natCast_eq_natCast_iff _ _ B').mp hprod_zmod)

/-- Shrinking-modulus modular binomial sequence computing $\binom{q}{i} \bmod B_i$ in $O(1)$-word
arithmetic via `binomModulus`. -/
def Nat.modBinom (m q : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | i + 1 =>
    let B := Nat.binomModulus m i
    let d := B.gcd (i + 1)
    let B' := Nat.binomModulus m (i + 1)
    let w := (i + 1) / d
    let X := (modBinom m q i * ((q % B + B - i % B) % B)) % B
    ((X / d) * (((w : ZMod B')⁻¹).val)) % B'

@[simp, grind =]
theorem Nat.modBinom_zero (m q : ℕ) : Nat.modBinom m q 0 = 1 % m :=
  rfl

@[simp, grind =]
theorem Nat.modBinom_succ (m q i : ℕ) :
    Nat.modBinom m q (i + 1) =
      let B := Nat.binomModulus m i
      let d := B.gcd (i + 1)
      let B' := Nat.binomModulus m (i + 1)
      let w := (i + 1) / d
      let X := (Nat.modBinom m q i * ((q % B + B - i % B) % B)) % B
      ((X / d) * (((w : ZMod B')⁻¹).val)) % B' :=
  rfl

/-- Every term `Nat.modBinom m q i` is strictly bounded by `Nat.binomModulus m i` (and by `m`). -/
theorem Nat.modBinom_lt {m : ℕ} (hm : 0 < m) (q i : ℕ) :
    Nat.modBinom m q i < Nat.binomModulus m i := by
  cases i with
  | zero => exact Nat.mod_lt 1 hm
  | succ i => exact Nat.mod_lt _ (binomModulus_pos hm (i + 1))

/-- Every term `Nat.modBinom m q i` is congruent to `q.choose i` modulo `Nat.binomModulus m i`. -/
theorem Nat.modBinom_modEq_choose {m : ℕ} (hm : 0 < m) (q i : ℕ) :
    Nat.modBinom m q i ≡ q.choose i [MOD Nat.binomModulus m i] := by
  induction i with
  | zero => simpa using Nat.mod_modEq 1 m
  | succ i ih => exact (binomModulus_step_modEq hm ih).2


/-- By Legendre's bound $\nu_p(i!) < i$ for $i \ge 1$, the shrinking modulus
`F.modulus.binomModulus i` multiplied by `c ^ i` is divisible by `F.modulus` whenever
`F.subModulus t ∣ c` and $1 \le t_j$ for all $j$. -/
theorem Nat.FactoredModulus.modulus_dvd_binomModulus_mul_pow {k : ℕ} (F : FactoredModulus k)
    {t : Fin k → ℕ} (ht : ∀ j, 1 ≤ t j) {c : ℕ} (hc : F.subModulus t ∣ c) (i : ℕ) :
    F.modulus ∣ Nat.binomModulus F.modulus i * c ^ i := by
  rcases eq_or_ne i 0 with rfl | hi0
  · simp
  refine dvd_trans ?_
    (Nat.mul_dvd_mul_left (Nat.binomModulus F.modulus i) (pow_dvd_pow_of_dvd hc i))
  have hm_pos : 0 < F.modulus := F.modulus_pos
  have hB_pos : 0 < Nat.binomModulus F.modulus i := binomModulus_pos hm_pos i
  have hT_pow_pos : 0 < F.subModulus t ^ i := Nat.pow_pos (F.subModulus_pos t)
  have hprod_ne : Nat.binomModulus F.modulus i * F.subModulus t ^ i ≠ 0 :=
    (Nat.mul_pos hB_pos hT_pow_pos).ne'
  nth_rw 1 [F.modulus_def]
  refine prod_dvd_of_pairwise_coprime (fun j₁ _ j₂ _ hj ↦ (F.coprime_primes hj).pow _ _)
    fun j _ ↦ ?_
  set p := F.primes j
  have hp : p.Prime := F.prime_primes j
  have : Fact p.Prime := ⟨hp⟩
  rw [hp.pow_dvd_iff_le_factorization hprod_ne,
    Nat.factorization_mul hB_pos.ne' hT_pow_pos.ne', Finsupp.add_apply]
  have hB_gcd : Nat.binomModulus F.modulus i * F.modulus.gcd (i !) = F.modulus := by
    rw [binomModulus_eq_div_gcd_factorial hm_pos i]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hgcd_ne : F.modulus.gcd (i !) ≠ 0 := (Nat.gcd_pos_of_pos_left _ hm_pos).ne'
  have hfact_eq := congrArg (fun x ↦ x.factorization p) hB_gcd
  rw [Nat.factorization_mul hB_pos.ne' hgcd_ne, Finsupp.add_apply,
    F.factorization_modulus j, Nat.factorization_gcd hm_pos.ne' (Nat.factorial_ne_zero i),
    Finsupp.inf_apply, F.factorization_modulus j, Nat.factorization_def (i !) hp] at hfact_eq
  have hleg : multiplicity p (i !) < i := _root_.multiplicity_factorial_lt_of_ne_zero p hi0
  have hp_dvd_T : p ∣ F.subModulus t :=
    dvd_trans (dvd_pow_self p (by have := ht j; omega))
      (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
  have hT_val : i ≤ (F.subModulus t ^ i).factorization p :=
    (hp.pow_dvd_iff_le_factorization hT_pow_pos.ne').mp (pow_dvd_pow_of_dvd hp_dvd_T i)
  have hmin_lt : min (F.exps j) (multiplicity p (i !)) < i := (min_le_right _ _).trans_lt hleg
  omega

/-- Any integer `C` congruent to `q.choose i` modulo `F.modulus.binomModulus i` produces the exact
term `(q.choose i : ZMod F.modulus) * (c : ZMod F.modulus) ^ i` modulo `F.modulus` whenever
`F.subModulus t ∣ c` and $1 \le t_j$ for all $j$. -/
theorem Nat.FactoredModulus.cast_mul_pow_eq_choose_mul_pow {k : ℕ} (F : FactoredModulus k)
    {t : Fin k → ℕ} (ht : ∀ j, 1 ≤ t j) {c : ℕ} (hc : F.subModulus t ∣ c) {q i C : ℕ}
    (hC : C ≡ q.choose i [MOD Nat.binomModulus F.modulus i]) :
    (C : ZMod F.modulus) * (c : ZMod F.modulus) ^ i =
      (q.choose i : ZMod F.modulus) * (c : ZMod F.modulus) ^ i := by
  have hC_int : (C : ℤ) ≡ (q.choose i : ℤ) [ZMOD (Nat.binomModulus F.modulus i : ℤ)] :=
    Int.natCast_modEq_iff.mpr hC
  rcases Int.modEq_iff_dvd.mp hC_int.symm with ⟨s, hs⟩
  have hdvd_m : (F.modulus : ℤ) ∣
      ((Nat.binomModulus F.modulus i : ℤ) * (c : ℤ) ^ i) * s := by
    have hnat := F.modulus_dvd_binomModulus_mul_pow ht hc i
    exact dvd_mul_of_dvd_left (by exact_mod_cast hnat) s
  have hzero_int : ((((C : ℤ) - (q.choose i : ℤ)) * (c : ℤ) ^ i : ℤ) : ZMod F.modulus) = 0 := by
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ F.modulus).mpr ?_
    have heq : ((C : ℤ) - (q.choose i : ℤ)) * (c : ℤ) ^ i =
        ((Nat.binomModulus F.modulus i : ℤ) * (c : ℤ) ^ i) * s := by
      rw [hs]
      ring
    rwa [heq]
  push_cast at hzero_int
  rw [sub_mul] at hzero_int
  exact sub_eq_zero.mp hzero_int

/-- When $1 < F.\mathrm{modulus}$, $1 \le t_i \le e_i$, and $\gcd(a, F.\mathrm{modulus}) = 1$,
the least residue $(a^\Phi) \bmod F.\mathrm{modulus}$ is at least $1$ and $(a^\Phi) \bmod
F.\mathrm{modulus} - 1$ is divisible by `F.subModulus t`. -/
theorem Nat.FactoredModulus.subModulus_dvd_pow_subTotient_mod_sub_one {k : ℕ}
    (F : FactoredModulus k) {t : Fin k → ℕ} (ht : ∀ i, 1 ≤ t i ∧ t i ≤ F.exps i) {a : ℕ}
    (ha : Nat.Coprime a F.modulus) (hm : 1 < F.modulus) :
    1 ≤ (a ^ F.subTotient t) % F.modulus ∧
      F.subModulus t ∣ (a ^ F.subTotient t) % F.modulus - 1 := by
  set Φ := F.subTotient t
  have ha_pow_cop : Nat.Coprime (a ^ Φ) F.modulus := ha.pow_left Φ
  have hmod_pos : 1 ≤ (a ^ Φ) % F.modulus := by
    refine Nat.one_le_iff_ne_zero.mpr fun h0 ↦ ?_
    have hdvd : F.modulus ∣ a ^ Φ := Nat.dvd_of_mod_eq_zero h0
    have h1 : F.modulus ∣ 1 := ha_pow_cop.gcd_eq_one ▸ Nat.dvd_gcd hdvd dvd_rfl
    have hle1 : F.modulus ≤ 1 := Nat.le_of_dvd zero_lt_one h1
    omega
  have hT_dvd_m : F.subModulus t ∣ F.modulus := F.subModulus_dvd_modulus fun i ↦ (ht i).2
  have ha_cop_T : Nat.Coprime a (F.subModulus t) := ha.coprime_dvd_right hT_dvd_m
  have heuler : a ^ Φ ≡ 1 [MOD F.subModulus t] := by
    have htot := F.totient_subModulus fun i ↦ (ht i).1
    simpa [Φ, htot] using Nat.ModEq.pow_totient ha_cop_T
  have hrem_mod : (a ^ Φ) % F.modulus ≡ a ^ Φ [MOD F.subModulus t] :=
    (Nat.mod_modEq (a ^ Φ) F.modulus).of_dvd hT_dvd_m
  have hrem_one : (a ^ Φ) % F.modulus ≡ 1 [MOD F.subModulus t] := hrem_mod.trans heuler
  exact ⟨hmod_pos, (Nat.modEq_iff_dvd' hmod_pos).mp hrem_one.symm⟩




/-- Truncated binomial reduction for modular exponentiation with factored modulus: for
`F : Nat.FactoredModulus k`, parameters $1 \le t_i \le e_i$, and $\gcd(a, F.\mathrm{modulus}) = 1$,
setting $\Phi = F.\mathrm{subTotient}\, t$, $r = n \bmod \Phi$, $q = \lfloor n / \Phi \rfloor$,
and $\ell = F.\mathrm{truncLen}\, t$,
$$a^n = a^r \sum_{i=0}^{\ell - 1} \binom{q}{i} (a^\Phi - 1)^i \quad \text{in }
\mathrm{ZMod}\, F.\mathrm{modulus}.$$ -/
theorem ZMod.pow_eq_pow_mod_mul_truncBinom {k : ℕ} (F : Nat.FactoredModulus k)
    {t : Fin k → ℕ} (ht : ∀ i, 1 ≤ t i ∧ t i ≤ F.exps i) {a : ℕ}
    (ha : Nat.Coprime a F.modulus) (n : ℕ) :
    let Φ := F.subTotient t
    let r := n % Φ
    let q := n / Φ
    let ell := F.truncLen t
    (a : ZMod F.modulus) ^ n =
      (a : ZMod F.modulus) ^ r *
        ∑ i ∈ Finset.range ell,
          (q.choose i : ZMod F.modulus) * ((a : ZMod F.modulus) ^ Φ - 1) ^ i := by
  rcases eq_or_ne F.modulus 1 with hm1 | hm_ne1
  · have : Subsingleton (ZMod F.modulus) := ZMod.subsingleton_iff.mpr hm1
    exact Subsingleton.elim _ _
  have hm_gt1 : 1 < F.modulus := by
    have := F.modulus_pos
    omega
  set Φ := F.subTotient t
  set r := n % Φ
  set q := n / Φ
  set ell := F.truncLen t
  set c := (a ^ Φ) % F.modulus - 1
  have hc_prop := F.subModulus_dvd_pow_subTotient_mod_sub_one ht ha hm_gt1
  have hc_cast : (c : ZMod F.modulus) = (a : ZMod F.modulus) ^ Φ - 1 := by
    dsimp [c]
    rw [Nat.cast_sub hc_prop.1, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one]
  have hvanish_ell : ∀ i, ell ≤ i → ((a : ZMod F.modulus) ^ Φ - 1) ^ i = 0 := by
    intro i hi
    rw [← hc_cast, ← Nat.cast_pow]
    have hdvd_T : F.subModulus t ^ ell ∣ c ^ i :=
      dvd_trans (Nat.pow_dvd_pow (F.subModulus t) hi) (pow_dvd_pow_of_dvd hc_prop.2 i)
    have hdvd_m : F.modulus ∣ c ^ i :=
      dvd_trans (F.modulus_dvd_subModulus_pow_truncLen fun j ↦ (ht j).1) hdvd_T
    exact (ZMod.natCast_eq_zero_iff _ _).mpr hdvd_m
  have hbinom_full :
      ((a : ZMod F.modulus) ^ Φ) ^ q =
        ∑ i ∈ Finset.range (q + 1),
          (q.choose i : ZMod F.modulus) * ((a : ZMod F.modulus) ^ Φ - 1) ^ i := by
    have hsplit : (a : ZMod F.modulus) ^ Φ = ((a : ZMod F.modulus) ^ Φ - 1) + 1 := by ring
    conv_lhs => rw [hsplit]
    rw [add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsum_eq :
      (∑ i ∈ Finset.range (q + 1),
          (q.choose i : ZMod F.modulus) * ((a : ZMod F.modulus) ^ Φ - 1) ^ i) =
        ∑ i ∈ Finset.range ell,
          (q.choose i : ZMod F.modulus) * ((a : ZMod F.modulus) ^ Φ - 1) ^ i := by
    set N := max (q + 1) ell
    have h1 :
        (∑ i ∈ Finset.range (q + 1),
            (q.choose i : ZMod F.modulus) * ((a : ZMod F.modulus) ^ Φ - 1) ^ i) =
          ∑ i ∈ Finset.range N,
            (q.choose i : ZMod F.modulus) * ((a : ZMod F.modulus) ^ Φ - 1) ^ i := by
      refine Finset.sum_subset (Finset.range_mono (le_max_left _ _)) fun i _ hi_not ↦ ?_
      rw [Finset.mem_range, not_lt] at hi_not
      rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
    have h2 :
        (∑ i ∈ Finset.range ell,
            (q.choose i : ZMod F.modulus) * ((a : ZMod F.modulus) ^ Φ - 1) ^ i) =
          ∑ i ∈ Finset.range N,
            (q.choose i : ZMod F.modulus) * ((a : ZMod F.modulus) ^ Φ - 1) ^ i := by
      refine Finset.sum_subset (Finset.range_mono (le_max_right _ _)) fun i _ hi_not ↦ ?_
      rw [Finset.mem_range, not_lt] at hi_not
      rw [hvanish_ell i hi_not, mul_zero]
    exact h1.trans h2.symm
  have hn_decomp : r + Φ * q = n := Nat.mod_add_div n Φ
  calc
    (a : ZMod F.modulus) ^ n = (a : ZMod F.modulus) ^ (r + Φ * q) := by rw [hn_decomp]
    _ = (a : ZMod F.modulus) ^ r * ((a : ZMod F.modulus) ^ Φ) ^ q := by
        rw [pow_add, pow_mul]
    _ = (a : ZMod F.modulus) ^ r *
          ∑ i ∈ Finset.range ell,
            (q.choose i : ZMod F.modulus) * ((a : ZMod F.modulus) ^ Φ - 1) ^ i := by
        rw [hbinom_full, hsum_eq]

/-- Truncated binomial modular exponentiation evaluated via the shrinking-modulus modular binomial
recurrence `Nat.modBinom` over `Finset.range (min (F.truncLen t) (n / F.subTotient t + 1))`. -/
theorem ZMod.pow_eq_pow_mod_mul_modBinom_sum {k : ℕ} (F : Nat.FactoredModulus k)
    {t : Fin k → ℕ} (ht : ∀ i, 1 ≤ t i ∧ t i ≤ F.exps i) {a : ℕ}
    (ha : Nat.Coprime a F.modulus) (n : ℕ) :
    let Φ := F.subTotient t
    let r := n % Φ
    let q := n / Φ
    let ell := F.truncLen t
    (a : ZMod F.modulus) ^ n =
      (a : ZMod F.modulus) ^ r *
        ∑ i ∈ Finset.range (min ell (q + 1)),
          (Nat.modBinom F.modulus q i : ZMod F.modulus) * ((a : ZMod F.modulus) ^ Φ - 1) ^ i := by
  rcases eq_or_ne F.modulus 1 with hm1 | hm_ne1
  · have : Subsingleton (ZMod F.modulus) := ZMod.subsingleton_iff.mpr hm1
    exact Subsingleton.elim _ _
  have hm_gt1 : 1 < F.modulus := by
    have := F.modulus_pos
    omega
  set Φ := F.subTotient t
  set r := n % Φ
  set q := n / Φ
  set ell := F.truncLen t
  set c := (a ^ Φ) % F.modulus - 1
  have hc_prop := F.subModulus_dvd_pow_subTotient_mod_sub_one ht ha hm_gt1
  have hc_cast : (c : ZMod F.modulus) = (a : ZMod F.modulus) ^ Φ - 1 := by
    dsimp [c]
    rw [Nat.cast_sub hc_prop.1, ZMod.natCast_mod, Nat.cast_pow, Nat.cast_one]
  rw [pow_eq_pow_mod_mul_truncBinom F ht ha n]
  congr 1
  have htrunc :
      (∑ i ∈ Finset.range (min ell (q + 1)),
          (q.choose i : ZMod F.modulus) * ((a : ZMod F.modulus) ^ Φ - 1) ^ i) =
        ∑ i ∈ Finset.range ell,
          (q.choose i : ZMod F.modulus) * ((a : ZMod F.modulus) ^ Φ - 1) ^ i := by
    refine Finset.sum_subset (Finset.range_mono (min_le_left _ _)) fun i hi_ell hi_min ↦ ?_
    rw [Finset.mem_range] at hi_ell
    rw [Finset.mem_range, not_lt, min_le_iff] at hi_min
    rcases hi_min with hle | hle
    · omega
    · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, zero_mul]
  rw [← htrunc]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hc_cast]
  exact (F.cast_mul_pow_eq_choose_mul_pow (fun j ↦ (ht j).1) hc_prop.2
    (Nat.modBinom_modEq_choose F.modulus_pos q i)).symm

private lemma ZMod.zmod_natCast_eq {m a b : ℕ} (h : a % m = b % m) :
    (a : ZMod m) = (b : ZMod m) :=
  (ZMod.natCast_eq_natCast_iff' a b m).mpr h

/-- Worked benchmark for $7^{123} \bmod 11^3$: decomposing $123 = 12 \cdot 10 + 3$ yields
$7^3 \equiv 343 \pmod{11^3}$, truncated binomial factor $23 \pmod{11^3}$, and
$7^{123} \equiv 1234 \pmod{11^3}$. -/
theorem ZMod.seven_pow_123_mod_eleven_cubed :
    (7 : ZMod Nat.factoredElevenCubed.modulus) ^ 3 = 343 ∧
      (∑ i ∈ Finset.range 3,
          ((12 : ℕ).choose i : ZMod (11 ^ 3)) * ((7 : ZMod (11 ^ 3)) ^ 10 - 1) ^ i) = 23 ∧
      (7 : ZMod (11 ^ 3)) ^ 123 = 1234 := by
  have hmod : Nat.factoredElevenCubed.modulus = 11 ^ 3 := Nat.modulus_factoredElevenCubed
  have h7_cast : (7 : ZMod (11 ^ 3)) = ((7 : ℕ) : ZMod (11 ^ 3)) := by norm_num
  have h1' : (7 : ZMod (11 ^ 3)) ^ 3 = 343 := by
    rw [h7_cast, ← Nat.cast_pow,
      show (343 : ZMod (11 ^ 3)) = ((343 : ℕ) : ZMod (11 ^ 3)) by norm_num]
    exact zmod_natCast_eq (by norm_num)
  have h7_10_sub : (7 : ZMod (11 ^ 3)) ^ 10 - 1 = ((1111 : ℕ) : ZMod (11 ^ 3)) := by
    have hpow10 : (7 : ZMod (11 ^ 3)) ^ 10 = ((1111 + 1 : ℕ) : ZMod (11 ^ 3)) := by
      rw [h7_cast, ← Nat.cast_pow]; exact zmod_natCast_eq (by norm_num)
    rw [hpow10, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  have h2 : (∑ i ∈ Finset.range 3,
      ((12 : ℕ).choose i : ZMod (11 ^ 3)) * ((7 : ZMod (11 ^ 3)) ^ 10 - 1) ^ i) = 23 := by
    have hsum_cast :
        (∑ i ∈ Finset.range 3,
            ((12 : ℕ).choose i : ZMod (11 ^ 3)) * ((7 : ZMod (11 ^ 3)) ^ 10 - 1) ^ i) =
          (((∑ i ∈ Finset.range 3, (12 : ℕ).choose i * 1111 ^ i : ℕ)) : ZMod (11 ^ 3)) := by
      rw [Nat.cast_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [h7_10_sub, Nat.cast_mul, Nat.cast_pow]
    have hc0 : (12 : ℕ).choose 0 = 1 := rfl
    have hc1 : (12 : ℕ).choose 1 = 12 := rfl
    have hc2 : (12 : ℕ).choose 2 = 66 := by decide
    rw [hsum_cast, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hc0, hc1, hc2, show (23 : ZMod (11 ^ 3)) = ((23 : ℕ) : ZMod (11 ^ 3)) by norm_num]
    exact zmod_natCast_eq (by norm_num)
  have hcop : Nat.Coprime 7 Nat.factoredElevenCubed.modulus := by rw [hmod]; norm_num
  have ht : ∀ i : Fin 1, 1 ≤ (fun _ : Fin 1 ↦ 1) i ∧
      (fun _ : Fin 1 ↦ 1) i ≤ Nat.factoredElevenCubed.exps i := by decide
  have hmain := pow_eq_pow_mod_mul_truncBinom Nat.factoredElevenCubed ht hcop 123
  have hphi : Nat.factoredElevenCubed.subTotient (fun _ ↦ 1) = 10 := by decide
  have hlen : Nat.factoredElevenCubed.truncLen (fun _ ↦ 1) = 4 := by decide
  dsimp only at hmain
  rw [hphi, hlen, hmod] at hmain
  have hmain' : (7 : ZMod (11 ^ 3)) ^ 123 = 1234 := by
    rw [← h7_cast] at hmain
    have h1111_3 : (((1111 : ℕ) : ZMod (11 ^ 3))) ^ 3 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; norm_num
    have hsum4 :
        (∑ i ∈ Finset.range 4,
            ((123 / 10).choose i : ZMod (11 ^ 3)) * ((7 : ZMod (11 ^ 3)) ^ 10 - 1) ^ i) =
          23 := by
      rw [show 123 / 10 = 12 by norm_num, Finset.sum_range_succ, h2, h7_10_sub, h1111_3,
        mul_zero, add_zero]
    rw [show 123 % 10 = 3 by norm_num, h1', hsum4] at hmain
    rw [hmain, show (343 : ZMod (11 ^ 3)) * 23 = ((343 * 23 : ℕ) : ZMod (11 ^ 3)) by norm_num,
      show (1234 : ZMod (11 ^ 3)) = ((1234 : ℕ) : ZMod (11 ^ 3)) by norm_num]
    exact zmod_natCast_eq (by norm_num)
  exact ⟨hmod ▸ h1', h2, hmain'⟩


/-! ## Pseudocode Counterexamples for Truncation Length and Composite Binomial Updates -/


/-- Off-by-one counterexample ($p = 3, e = 3, t_1 = 2, a = 2, n = 6$) on `factoredThreeCubed`:
using $\max_i \lfloor e_i / t_i \rfloor = \lfloor 3 / 2 \rfloor = 1$ instead of
`factoredThreeCubed.truncLen (fun _ ↦ 2) = 2` drops the nonzero $i = 1$ term and produces
$1 \not\equiv 10 \equiv 2^6 \pmod{27}$. -/
theorem Nat.truncLen_off_by_one_counterexample :
    let F := factoredThreeCubed
    let t : Fin 1 → ℕ := fun _ ↦ 2
    let Φ := F.subTotient t
    let r := 6 % Φ
    let q := 6 / Φ
    let ellPseudocode := Finset.univ.sup (fun i ↦ F.exps i / t i)
    Nat.Coprime 2 F.modulus ∧
      (∀ i, 1 ≤ t i ∧ t i ≤ F.exps i) ∧
      ellPseudocode = 1 ∧
      F.truncLen t = 2 ∧
      ((2 : ZMod F.modulus) ^ 6).val = 10 ∧
      ((2 : ZMod F.modulus) ^ r *
        ∑ i ∈ Finset.range ellPseudocode,
          (q.choose i : ZMod F.modulus) * ((2 : ZMod F.modulus) ^ Φ - 1) ^ i).val = 1 := by
  decide

/-- Naive single-modulus binomial recurrence from the pseudocode loop
`choose <- (((choose * (q - i)) % m) // v_{i+1} * u_{i+1}) % m`, evaluated with exact inverse pairs
`(u_{i+1}, v_{i+1}) = m.inversePair (i + 1)`. -/
def Nat.naiveAlg4Choose (m q : ℕ) : ℕ → ℕ
  | 0 => 1
  | i + 1 =>
    (((naiveAlg4Choose m q i * (q - i)) % m) / (Nat.inversePair m (i + 1)).2 *
      (Nat.inversePair m (i + 1)).1) % m

@[simp, grind =]
theorem Nat.naiveAlg4Choose_zero (m q : ℕ) : Nat.naiveAlg4Choose m q 0 = 1 := rfl

@[simp, grind =]
theorem Nat.naiveAlg4Choose_succ (m q i : ℕ) :
    Nat.naiveAlg4Choose m q (i + 1) =
      (((Nat.naiveAlg4Choose m q i * (q - i)) % m) / (Nat.inversePair m (i + 1)).2 *
        (Nat.inversePair m (i + 1)).1) % m := rfl

/-- Composite-modulus counterexample ($m = 2^1 \cdot 3^6 = 1458$, $t = (1, 1)$, $a = 5$, $n = 24$)
on `factoredComposite1458`: reducing `choose * (q - i)` modulo $m = 1458$ at $i = 3$ ($q = 12$)
yields $1980 \bmod 1458 = 522$, which is not divisible by $v_4 = 4$, and causes the naive
pseudocode binomial sum (for both $\ell = 6$ and $\ell = 7$) to disagree with $5^{24} \bmod 1458$,
whereas `modBinom` recovers $5^{24} \bmod 1458$ exactly. -/
theorem Nat.naiveAlg4Choose_composite_counterexample :
    let F := factoredComposite1458
    let t : Fin 2 → ℕ := fun _ ↦ 1
    let m := F.modulus
    let Φ := F.subTotient t
    let r := 24 % Φ
    let q := 24 / Φ
    Nat.Coprime 5 m ∧
      (∀ i, 1 ≤ t i ∧ t i ≤ F.exps i) ∧
      ¬ (Nat.primePartOf m 4 ∣ (Nat.naiveAlg4Choose m q 3 * (q - 3)) % m) ∧
      (5 : ZMod m) ^ r *
        (∑ i ∈ Finset.range 6,
          (Nat.naiveAlg4Choose m q i : ZMod m) * ((5 : ZMod m) ^ Φ - 1) ^ i) ≠ (5 : ZMod m) ^ 24 ∧
      (5 : ZMod m) ^ r *
        (∑ i ∈ Finset.range (F.truncLen t),
          (Nat.naiveAlg4Choose m q i : ZMod m) * ((5 : ZMod m) ^ Φ - 1) ^ i) ≠ (5 : ZMod m) ^ 24 ∧
      (5 : ZMod m) ^ r *
        (∑ i ∈ Finset.range (F.truncLen t),
          (Nat.modBinom m q i : ZMod m) * ((5 : ZMod m) ^ Φ - 1) ^ i) = (5 : ZMod m) ^ 24 := by
  have hm : factoredComposite1458.modulus = 1458 := modulus_factoredComposite1458
  have hphi : factoredComposite1458.subTotient (fun _ ↦ 1) = 2 := by decide
  have hlen : factoredComposite1458.truncLen (fun _ ↦ 1) = 7 := by decide
  have hcop1458 : Nat.Coprime 5 1458 := by norm_num
  have hcop : Nat.Coprime 5 factoredComposite1458.modulus := hm ▸ hcop1458
  have ht : ∀ i : Fin 2, 1 ≤ (fun _ : Fin 2 ↦ 1) i ∧
      (fun _ : Fin 2 ↦ 1) i ≤ factoredComposite1458.exps i := by decide
  have hcorrect := ZMod.pow_eq_pow_mod_mul_modBinom_sum factoredComposite1458 ht hcop 24
  dsimp only at hcorrect ⊢
  rw [hphi, hlen, hm] at hcorrect ⊢
  rw [show min 7 (24 / 2 + 1) = 7 by norm_num] at hcorrect
  have hip1 : Nat.inversePair 1458 1 = (1, 1) :=
    inversePair_eq_of_witness (by omega) (by omega) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hip2 : Nat.inversePair 1458 2 = (1, 2) :=
    inversePair_eq_of_witness (by omega) (by omega) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hip3 : Nat.inversePair 1458 3 = (1, 3) :=
    inversePair_eq_of_witness (by omega) (by omega) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hip4 : Nat.inversePair 1458 4 = (1, 4) :=
    inversePair_eq_of_witness (by omega) (by omega) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hip5 : Nat.inversePair 1458 5 = (875, 1) :=
    inversePair_eq_of_witness (by omega) (by omega) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hv4 : Nat.primePartOf 1458 4 = 4 :=
    primePartOf_eq_of_dvd_pow_coprime (by omega) (by omega) (by norm_num) (s := 2)
      (by norm_num) (by norm_num)
  have hc0 : Nat.naiveAlg4Choose 1458 12 0 = 1 := rfl
  have hc1 : Nat.naiveAlg4Choose 1458 12 1 = 12 := by
    rw [naiveAlg4Choose_succ, hc0, hip1]; norm_num
  have hc2 : Nat.naiveAlg4Choose 1458 12 2 = 66 := by
    rw [naiveAlg4Choose_succ, hc1, hip2]; norm_num
  have hc3 : Nat.naiveAlg4Choose 1458 12 3 = 220 := by
    rw [naiveAlg4Choose_succ, hc2, hip3]; norm_num
  have hc4 : Nat.naiveAlg4Choose 1458 12 4 = 130 := by
    rw [naiveAlg4Choose_succ, hc3, hip4]; norm_num
  have hc5 : Nat.naiveAlg4Choose 1458 12 5 = 208 := by
    rw [naiveAlg4Choose_succ, hc4, hip5]; norm_num
  have hq12 : 24 / 2 = 12 := by norm_num
  have hr0 : 24 % 2 = 0 := by norm_num
  have h5_2 : (5 : ZMod 1458) ^ 2 - 1 = ((24 : ℕ) : ZMod 1458) := by norm_num
  have hsum6_ne :
      (5 : ZMod 1458) ^ (24 % 2) *
        (∑ i ∈ Finset.range 6,
          (Nat.naiveAlg4Choose 1458 (24 / 2) i : ZMod 1458) * ((5 : ZMod 1458) ^ 2 - 1) ^ i) ≠
        (5 : ZMod 1458) ^ 24 := by
    rw [hq12, hr0, pow_zero, one_mul, h5_2]
    have hcast_sum :
        (∑ i ∈ Finset.range 6,
            (Nat.naiveAlg4Choose 1458 12 i : ZMod 1458) * ((24 : ℕ) : ZMod 1458) ^ i) =
          ((∑ i ∈ Finset.range 6, Nat.naiveAlg4Choose 1458 12 i * 24 ^ i : ℕ) : ZMod 1458) := by
      rw [Nat.cast_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [Nat.cast_mul, Nat.cast_pow]
    rw [hcast_sum]
    iterate 5 rw [Finset.sum_range_succ]
    rw [Finset.sum_range_one, hc0, hc1, hc2, hc3, hc4, hc5,
      show (5 : ZMod 1458) ^ 24 = ((5 ^ 24 : ℕ) : ZMod 1458) by norm_num]
    exact (ZMod.natCast_eq_natCast_iff' _ _ 1458).not.mpr (by norm_num)
  refine ⟨hcop1458, ht, by rw [hq12, hc3, hv4]; norm_num, hsum6_ne, ?_,
    by simpa using hcorrect.symm⟩
  have h24_6 : ((5 : ZMod 1458) ^ 2 - 1) ^ 6 = 0 := by
    rw [h5_2, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]; norm_num
  rw [Finset.sum_range_succ, h24_6, mul_zero, add_zero]
  exact hsum6_ne




end Papers.arxiv_2401_10497

end
