module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jineon Baek, Seewoo Lee, "Formalizing
   Mason-Stothers Theorem and its Corollaries in Lean 4", arXiv:2408.15180 (v1),
   https://arxiv.org/abs/2408.15180v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
public import Papers.arxiv_2408_15180.MasonStothers

import Mathlib.FieldTheory.Finite.Basic

/-!
# Corollaries of Mason--Stothers: Elliptic Curve Non-Parametrizability and Davenport's Theorem

This module formalizes the remaining corollaries of the Mason--Stothers theorem from Sections 2,
6.2, and 6.3 of Jineon Baek and Seewoo Lee, *Formalizing Mason--Stothers Theorem and its
Corollaries in Lean 4* (`arXiv:2408.15180v1`):

1. **Coprime Power Association in Unique Factorization Monoids** (Section 6.2.2):
   if $a^m$ and $b^n$ are associated for nonzero elements $a, b$ and coprime nonzero exponents
   $m, n$, then there exists $c \neq 0$ such that $a$ is associated to $c^n$ and $b$ is associated
   to $c^m$ (`associated_pow_pow_coprime_of_ufd`, `associated_pow_pow_coprime_iff`,
   `associated_pow_pow_coprime_equiv`).
2. **Non-Parametrizability of the Elliptic Curve $y^2 = x^3 + 1$**: over any field $k$ whose
characteristic does not divide $6$
   (equivalently $\mathrm{char}(k) \neq 2, 3$, proved in `not_ringChar_dvd_six_iff`), any rational
   functions $x, y \in k(t)$ satisfying $y^2 = x^3 + 1$ are constants (`IsConst`,
   `no_parametrization_y2_x3_1`).
3. **Stothers' Non-Coprime Variant of the Mason--Stothers Theorem**
   (`\label{thm:mason-stothers-nocoprime}`, Section 6.3.1): over a field $k$ of characteristic
   zero, any nonzero polynomials $a, b, c \in k[X]$ with $a + b + c = 0$ are either all constants
   or satisfy $\max\{\deg(a), \deg(b), \deg(c)\} < \deg(\mathrm{rad}(a)) + \deg(\mathrm{rad}(b)) +
   \deg(c)$ (`abc'_char0`), together with the positive-characteristic analysis of
   $(t^{p+1}, -t(1 + t)^p, t)$ (which violates the bound for every odd prime $p \ge 3$ but
   satisfies $3 < 4$ at $p = 2$, proved in `abc'_char_p_counterexample` and
   `abc'_char2_claimed_example_satisfies_bound`) and the all-primes counterexample
   $(t^{p^2 + 1}, -t(1 + t)^{p^2}, t)$ (`abc'_char_p_counterexample_all_primes`).
4. **Davenport's Theorem and its Arbitrary-Characteristic Variant**: over a field $k$ of
characteristic zero, any non-constant
   polynomials $a, b \in k[X]$ with $a^3 - b^2 \neq 0$ satisfy
   $\deg(a) + 2 \le 2 \deg(a^3 - b^2)$ (`davenport`, `davenport_rat_ineq`); over a field of
   arbitrary characteristic, coprime polynomials $a, b \in k[X]$ with $a' \neq 0$ and $b' \neq 0$
   satisfy $\deg(a) + 2 \le 2 \deg(a^3 - b^2)$ (`davenport'`), complemented by the
   characteristic-$2$ counterexample $(t^4, t^6 + t)$ (`davenport_zmod2_counterexample`) and the
   sharpness witness $(t^2 + 2, t^3 + 3t) \in \mathbb{Q}[t]^2$ attaining equality
   $\deg(a) + 2 = 4 = 2 \deg(a^3 - b^2)$ (`davenport_rat_sharpness_witness`).

## Main declarations

* `Papers.arxiv_2408_15180.associated_pow_pow_coprime_of_ufd`,
  `Papers.arxiv_2408_15180.associated_pow_pow_coprime_iff`,
  `Papers.arxiv_2408_15180.associated_pow_pow_coprime_equiv`: Section 6.2.2 UFD power lemma.
* `Papers.arxiv_2408_15180.IsConst`, `Papers.arxiv_2408_15180.isConst_def`,
  `Papers.arxiv_2408_15180.isConst_iff`, `Papers.arxiv_2408_15180.isConst_C`,
  `Papers.arxiv_2408_15180.not_ringChar_dvd_six_iff`,
  `Papers.arxiv_2408_15180.no_parametrization_y2_x3_1`:
  Theorem 3 and Section 6.2.
* `Papers.arxiv_2408_15180.abc'_char0`,
  `Papers.arxiv_2408_15180.abc'_char_p_counterexample`,
  `Papers.arxiv_2408_15180.abc'_char2_claimed_example_satisfies_bound`,
  `Papers.arxiv_2408_15180.abc'_char_p_counterexample_all_primes`:
  Theorem 5 and Section 6.3.1.
* `Papers.arxiv_2408_15180.davenport`, `Papers.arxiv_2408_15180.davenport_rat_ineq`,
  `Papers.arxiv_2408_15180.davenport'`,
  `Papers.arxiv_2408_15180.davenport_zmod2_counterexample`,
  `Papers.arxiv_2408_15180.davenport_rat_sharpness_witness`:
  Theorem 4 and Section 6.3.2--6.3.3.

## Source correspondence

* `2statement-informal.tex`:
  * `\label{cor:elliptic}` (lines 42--45) — `Papers.arxiv_2408_15180.no_parametrization_y2_x3_1`,
    `Papers.arxiv_2408_15180.not_ringChar_dvd_six_iff`.
  * `\label{cor:davenport}` (lines 52--59) — `Papers.arxiv_2408_15180.davenport`,
    `Papers.arxiv_2408_15180.davenport_rat_ineq`.
* `62elliptic.tex`:
  * `\label{subsec:pf-elliptic}` (lines 22--40) — `Papers.arxiv_2408_15180.IsConst`,
    `Papers.arxiv_2408_15180.no_parametrization_y2_x3_1`,
    `Papers.arxiv_2408_15180.associated_pow_pow_coprime_iff`,
    `Papers.arxiv_2408_15180.associated_pow_pow_coprime_of_ufd`.
* `63davenport.tex`:
  * `\label{thm:mason-stothers-nocoprime}` (lines 10--59) —
    `Papers.arxiv_2408_15180.abc'_char0`,
    `Papers.arxiv_2408_15180.abc'_char_p_counterexample`,
    `Papers.arxiv_2408_15180.abc'_char2_claimed_example_satisfies_bound`,
    `Papers.arxiv_2408_15180.abc'_char_p_counterexample_all_primes`.
  * `\label{subsec:pf-davenport}` (lines 84--96) — `Papers.arxiv_2408_15180.davenport`,
    `Papers.arxiv_2408_15180.davenport'`,
    `Papers.arxiv_2408_15180.davenport_zmod2_counterexample`.

## Formalization Notes

See `README.md#formalization-notes`, Item 1, regarding the characteristic-$p$ counterexample
remark in `63davenport.tex` (line 19) at $p = 2$.
-/

@[expose] public section

open Polynomial UniqueFactorizationMonoid
open scoped Polynomial

namespace Papers.arxiv_2408_15180

/-! ### Section 6.2.2: Coprime Power Association in Unique Factorization Monoids -/

section AssociatedPowCoprime

private lemma Associated.pow {M : Type*} [CommMonoid M] {x y : M}
    (h : Associated x y) (k : ℕ) : Associated (x ^ k) (y ^ k) := by
  rcases h with ⟨u, rfl⟩
  exact ⟨u ^ k, by rw [Units.val_pow_eq_pow_val, mul_pow]⟩

private lemma associated_pow_pow_lt_step {M : Type*} [CommMonoidWithZero M]
    [UniqueFactorizationMonoid M]
    {a b : M} (ha : a ≠ 0) (hb : b ≠ 0) {m n : ℕ} (hlt : m < n)
    (h : Associated (a ^ m) (b ^ n)) (hcp : m.Coprime n) :
    ∃ a' : M, a' ≠ 0 ∧ a = b * a' ∧
      Associated (a' ^ m) (b ^ (n - m)) ∧ m.Coprime (n - m) := by
  have hn : n ≠ 0 := by omega
  have hba : b ∣ a := by
    rw [UniqueFactorizationMonoid.dvd_iff_multiplicity_le hb ha]
    intro q hq
    have hmult := (UniqueFactorizationMonoid.associated_iff_multiplicity_eq
      (pow_ne_zero m ha) (pow_ne_zero n hb)).mp h q hq
    rw [multiplicity_pow hq, multiplicity_pow hq] at hmult
    nlinarith
  obtain ⟨a', rfl⟩ := hba
  have ha' : a' ≠ 0 := right_ne_zero_of_mul ha
  have hpow_b : b ^ n = b ^ m * b ^ (n - m) := by
    rw [← pow_add, Nat.add_sub_cancel' hlt.le]
  obtain ⟨u, hu⟩ := h
  have hu' : a' ^ m * u = b ^ (n - m) := by
    apply mul_left_cancel₀ (pow_ne_zero m hb)
    rw [← mul_assoc, ← mul_pow, hu, hpow_b]
  have hcp' : m.Coprime (n - m) := by
    apply Nat.eq_one_of_dvd_one
    rw [← hcp]
    refine Nat.dvd_gcd (Nat.gcd_dvd_left m (n - m)) ?_
    have hdvd : m.gcd (n - m) ∣ m + (n - m) :=
      Nat.dvd_add (Nat.gcd_dvd_left m (n - m)) (Nat.gcd_dvd_right m (n - m))
    rwa [Nat.add_sub_cancel' hlt.le] at hdvd
  exact ⟨a', ha', rfl, ⟨u, hu'⟩, hcp'⟩

private lemma associated_pow_pow_coprime_aux {M : Type*} [CommMonoidWithZero M]
    [UniqueFactorizationMonoid M] :
    ∀ (s : ℕ) {a b : M} (_ha : a ≠ 0) (_hb : b ≠ 0) {m n : ℕ} (_hm : m ≠ 0) (_hn : n ≠ 0),
      m + n = s → Associated (a ^ m) (b ^ n) → m.Coprime n →
      ∃ c : M, c ≠ 0 ∧ Associated a (c ^ n) ∧ Associated b (c ^ m) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro a b ha hb m n hm hn hs h hcp
    rcases lt_trichotomy m n with hlt | rfl | hgt
    · obtain ⟨a', ha', rfl, h', hcp'⟩ := associated_pow_pow_lt_step ha hb hlt h hcp
      have hn_sub : n - m ≠ 0 := by omega
      obtain ⟨c, hc0, ha'c, hbc⟩ :=
        ih (m + (n - m)) (by omega) ha' hb hm hn_sub rfl h' hcp'
      refine ⟨c, hc0, ?_, hbc⟩
      have hpow_c : c ^ m * c ^ (n - m) = c ^ n := by
        rw [← pow_add, Nat.add_sub_cancel' hlt.le]
      rw [← hpow_c]
      exact hbc.mul_mul ha'c
    · have hm1 : m = 1 := by simpa [Nat.Coprime] using hcp
      subst hm1
      simp only [pow_one] at h ⊢
      exact ⟨a, ha, Associated.rfl, h.symm⟩
    · obtain ⟨b', hb', rfl, h', hcp'⟩ :=
        associated_pow_pow_lt_step hb ha hgt h.symm hcp.symm
      have hm_sub : m - n ≠ 0 := by omega
      obtain ⟨c, hc0, hb'c, hac⟩ :=
        ih (n + (m - n)) (by omega) hb' ha hn hm_sub rfl h' hcp'
      refine ⟨c, hc0, hac, ?_⟩
      have hpow_c : c ^ n * c ^ (m - n) = c ^ m := by
        rw [← pow_add, Nat.add_sub_cancel' hgt.le]
      rw [← hpow_c]
      exact hac.mul_mul hb'c

/-- In any unique factorization monoid $M$, if $a^m$ and $b^n$ are associated for nonzero
$a, b \in M$ and coprime nonzero exponents $m, n \in \mathbb{N}$, then there exists $c \in M$ with
$c \neq 0$ such that $a$ is associated to $c^n$ and $b$ is associated to $c^m$. -/
theorem associated_pow_pow_coprime_of_ufd {M : Type*} [CommMonoidWithZero M]
    [UniqueFactorizationMonoid M]
    {a b : M} (ha : a ≠ 0) (hb : b ≠ 0)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : Associated (a ^ m) (b ^ n)) (hcp : m.Coprime n) :
    ∃ c : M, c ≠ 0 ∧ Associated a (c ^ n) ∧ Associated b (c ^ m) :=
  associated_pow_pow_coprime_aux (m + n) ha hb hm hn rfl h hcp

/-- **Coprime Power Association for Polynomials**: for nonzero polynomials $a, b \in k[X]$ and
coprime nonzero natural numbers $m, n$, if $a^m$ and $b^n$ are associated, then there exists a
nonzero polynomial $c \in k[X]$ such that $a$ is associated to $c^n$ and $b$ is associated to
$c^m$. -/
theorem associated_pow_pow_coprime_iff {k : Type*} [Field k]
    {a b : k[X]} (ha : a ≠ 0) (hb : b ≠ 0)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (h : Associated (a ^ m) (b ^ n)) (hcp : m.Coprime n) :
    ∃ c : k[X], c ≠ 0 ∧ Associated a (c ^ n) ∧ Associated b (c ^ m) :=
  associated_pow_pow_coprime_of_ufd ha hb hm hn h hcp

/-- Bidirectional equivalence form of `associated_pow_pow_coprime_of_ufd` in any unique
factorization monoid $M$. -/
theorem associated_pow_pow_coprime_equiv {M : Type*} [CommMonoidWithZero M]
    [UniqueFactorizationMonoid M]
    {a b : M} (ha : a ≠ 0) (hb : b ≠ 0)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) (hcp : m.Coprime n) :
    Associated (a ^ m) (b ^ n) ↔
      ∃ c : M, c ≠ 0 ∧ Associated a (c ^ n) ∧ Associated b (c ^ m) := by
  refine ⟨fun h ↦ associated_pow_pow_coprime_of_ufd ha hb hm hn h hcp, ?_⟩
  rintro ⟨c, _, hac, hbc⟩
  have h1 : Associated (a ^ m) ((c ^ n) ^ m) := Associated.pow hac m
  have h2 : Associated (b ^ n) ((c ^ m) ^ n) := Associated.pow hbc n
  rw [← pow_mul, mul_comm n m, pow_mul] at h1
  exact h1.trans h2.symm

end AssociatedPowCoprime

/-! ### Non-Parametrizability of $y^2 = x^3 + 1$ -/

section EllipticCurve

variable {k : Type*} [Field k]

/-- A rational function $x \in k(t)$ is constant if it lies in the image of `RatFunc.C : k →+*
RatFunc k`. -/
def IsConst (x : RatFunc k) : Prop :=
  ∃ c : k, x = RatFunc.C c

/-- Definitional unfolding of `IsConst`. -/
theorem isConst_def (x : RatFunc k) :
    IsConst x ↔ ∃ c : k, x = RatFunc.C c :=
  Iff.rfl

/-- Unfolding `@[simp]` characterization of `IsConst`. -/
@[simp, grind =]
theorem isConst_iff {x : RatFunc k} :
    IsConst x ↔ ∃ c : k, x = RatFunc.C c :=
  Iff.rfl

/-- Every constant rational function `RatFunc.C c` satisfies `IsConst`. -/
theorem isConst_C (c : k) : IsConst (RatFunc.C c) :=
  ⟨c, rfl⟩

/-- For any field $k$, the characteristic condition $\mathrm{char}(k) \nmid 6$ is equivalent to
$\mathrm{char}(k) \neq 2$ and $\mathrm{char}(k) \neq 3$. -/
theorem not_ringChar_dvd_six_iff :
    ¬ ringChar k ∣ 6 ↔ ringChar k ≠ 2 ∧ ringChar k ≠ 3 := by
  constructor
  · intro h
    exact ⟨fun h2 ↦ h (h2 ▸ ⟨3, rfl⟩), fun h3 ↦ h (h3 ▸ ⟨2, rfl⟩)⟩
  · rintro ⟨h2, h3⟩ hdvd
    rcases CharP.char_is_prime_or_zero k (ringChar k) with hp | h0
    · have h23 : ringChar k ∣ 2 ∨ ringChar k ∣ 3 :=
        hp.dvd_mul.mp (show ringChar k ∣ 2 * 3 from hdvd)
      rcases h23 with h | h
      · exact h2 (((Nat.dvd_prime Nat.prime_two).mp h).resolve_left hp.ne_one)
      · exact h3 (((Nat.dvd_prime Nat.prime_three).mp h).resolve_left hp.ne_one)
    · rw [h0, zero_dvd_iff] at hdvd
      exact absurd hdvd (by decide)

private lemma isConst_of_natDegree_num_denom_eq_zero {x : RatFunc k}
    (hnum : x.num.natDegree = 0) (hdenom : x.denom.natDegree = 0) :
    IsConst x := by
  obtain ⟨c, hc⟩ := Polynomial.natDegree_eq_zero.mp hnum
  have hden1 : x.denom = 1 := Polynomial.eq_one_of_monic_natDegree_zero x.monic_denom hdenom
  refine ⟨c, ?_⟩
  rw [← x.num_div_denom, ← hc, hden1, map_one, div_one, RatFunc.algebraMap_C]

private lemma ratFunc_cleared_eq {x y : RatFunc k} (eqn : y ^ 2 = x ^ 3 + 1) :
    y.num ^ 2 * x.denom ^ 3 = (x.num ^ 3 + x.denom ^ 3) * y.denom ^ 2 := by
  have hx_den : algebraMap k[X] (RatFunc k) x.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero x.denom_ne_zero
  have hy_den : algebraMap k[X] (RatFunc k) y.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero y.denom_ne_zero
  have hrat :
      algebraMap k[X] (RatFunc k) (y.num ^ 2 * x.denom ^ 3) =
        algebraMap k[X] (RatFunc k) ((x.num ^ 3 + x.denom ^ 3) * y.denom ^ 2) := by
    simp only [map_mul, map_add, map_pow]
    have hx := x.num_div_denom.symm
    have hy := y.num_div_denom.symm
    have heqn := eqn
    rw [hx, hy, div_pow, div_pow] at heqn
    have hcleared :
        (algebraMap k[X] (RatFunc k) y.num ^ 2 / algebraMap k[X] (RatFunc k) y.denom ^ 2) *
          (algebraMap k[X] (RatFunc k) x.denom ^ 3 *
            algebraMap k[X] (RatFunc k) y.denom ^ 2) =
        (algebraMap k[X] (RatFunc k) x.num ^ 3 / algebraMap k[X] (RatFunc k) x.denom ^ 3 + 1) *
          (algebraMap k[X] (RatFunc k) x.denom ^ 3 *
            algebraMap k[X] (RatFunc k) y.denom ^ 2) :=
      congrArg (· * (algebraMap k[X] (RatFunc k) x.denom ^ 3 *
        algebraMap k[X] (RatFunc k) y.denom ^ 2)) heqn
    have hx3 : algebraMap k[X] (RatFunc k) x.denom ^ 3 ≠ 0 := pow_ne_zero 3 hx_den
    have hy2 : algebraMap k[X] (RatFunc k) y.denom ^ 2 ≠ 0 := pow_ne_zero 2 hy_den
    field_simp [hx3, hy2] at hcleared
    linear_combination hcleared
  exact RatFunc.algebraMap_injective k hrat

/-- **Non-Parametrizability of the Elliptic Curve $y^2 = x^3 + 1$**: over any field $k$ whose
characteristic does not divide $6$ ($\mathrm{char}(k) \neq 2, 3$), if rational functions
$x, y \in k(t)$ satisfy $y^2 = x^3 + 1$, then both $x$ and $y$ are constants in $k$. -/
theorem no_parametrization_y2_x3_1
    (chk : ¬ ringChar k ∣ 6) {x y : RatFunc k} (eqn : y ^ 2 = x ^ 3 + 1) :
    IsConst x ∧ IsConst y := by
  classical
  have hpoly := ratFunc_cleared_eq eqn
  set m := x.num
  set M := x.denom
  set n := y.num
  set N := y.denom
  have hM : M ≠ 0 := x.denom_ne_zero
  have hN : N ≠ 0 := y.denom_ne_zero
  have hmM : IsCoprime m M := x.isCoprime_num_denom
  have hnN : IsCoprime n N := y.isCoprime_num_denom
  have hM_dvd_N : M ^ 3 ∣ N ^ 2 := by
    have hdvd : M ^ 3 ∣ (m ^ 3 + M ^ 3) * N ^ 2 := ⟨n ^ 2, by linear_combination hpoly.symm⟩
    have hdvd' : M ^ 3 ∣ m ^ 3 * N ^ 2 := by
      rw [add_mul] at hdvd
      exact (dvd_add_left (dvd_mul_right (M ^ 3) (N ^ 2))).mp hdvd
    exact hmM.pow.symm.dvd_of_dvd_mul_left hdvd'
  have hN_dvd_M : N ^ 2 ∣ M ^ 3 := by
    have hdvd : N ^ 2 ∣ n ^ 2 * M ^ 3 := ⟨m ^ 3 + M ^ 3, by linear_combination hpoly⟩
    exact hnN.pow.symm.dvd_of_dvd_mul_left hdvd
  have hassoc : Associated (M ^ 3) (N ^ 2) := associated_of_dvd_dvd hM_dvd_N hN_dvd_M
  obtain ⟨e, he, hMe, hNe⟩ := associated_pow_pow_coprime_iff hM hN
    (by decide : 3 ≠ 0) (by decide : 2 ≠ 0) hassoc (by decide : (3 : ℕ).Coprime 2)
  set e₀ := normalize e
  have he₀_monic : e₀.Monic := Polynomial.monic_normalize he
  have he₀ : e₀ ≠ 0 := he₀_monic.ne_zero
  have hMe₀ : Associated M (e₀ ^ 2) := hMe.trans (Associated.pow (associated_normalize e) 2)
  have hNe₀ : Associated N (e₀ ^ 3) := hNe.trans (Associated.pow (associated_normalize e) 3)
  have hM_eq : M = e₀ ^ 2 :=
    hMe₀.eq_of_normalized x.monic_denom.normalize_eq_self (he₀_monic.pow 2).normalize_eq_self
  have hN_eq : N = e₀ ^ 3 :=
    hNe₀.eq_of_normalized y.monic_denom.normalize_eq_self (he₀_monic.pow 3).normalize_eq_self
  have heqn_e₀ : m ^ 3 + e₀ ^ 6 = n ^ 2 := by
    apply mul_right_cancel₀ (pow_ne_zero 6 he₀)
    have hM3 : M ^ 3 = e₀ ^ 6 := by rw [hM_eq, ← pow_mul]
    have hN2 : N ^ 2 = e₀ ^ 6 := by rw [hN_eq, ← pow_mul]
    calc (m ^ 3 + e₀ ^ 6) * e₀ ^ 6
        = (m ^ 3 + M ^ 3) * N ^ 2 := by rw [hM3, hN2]
      _ = n ^ 2 * M ^ 3 := hpoly.symm
      _ = n ^ 2 * e₀ ^ 6 := by rw [hM3]
  by_cases hm0 : m = 0
  · have hx0 : x = 0 := by
      rw [← x.num_div_denom]
      change algebraMap k[X] (RatFunc k) m / algebraMap k[X] (RatFunc k) M = 0
      rw [hm0, map_zero, zero_div]
    have hx_const : IsConst x := ⟨0, by rw [hx0, map_zero]⟩
    have hM_unit : IsUnit M := by
      rcases hmM with ⟨a, b, hab⟩
      rw [hm0, mul_zero, zero_add] at hab
      exact isUnit_iff_exists_inv'.mpr ⟨b, hab⟩
    have hM_deg0 : M.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hM_unit
    have he₀_deg0 : e₀.natDegree = 0 := by
      rw [hM_eq, Polynomial.natDegree_pow] at hM_deg0
      omega
    have hN_deg0 : N.natDegree = 0 := by
      rw [hN_eq, Polynomial.natDegree_pow, he₀_deg0, mul_zero]
    have hn_deg0 : n.natDegree = 0 := by
      have hn2 : n ^ 2 = e₀ ^ 6 := by rw [← heqn_e₀, hm0, zero_pow (by decide), zero_add]
      have hdeg := congrArg Polynomial.natDegree hn2
      rw [Polynomial.natDegree_pow, Polynomial.natDegree_pow, he₀_deg0, mul_zero] at hdeg
      omega
    exact ⟨hx_const, isConst_of_natDegree_num_denom_eq_zero hn_deg0 hN_deg0⟩
  · by_cases hn0 : n = 0
    · have hy0 : y = 0 := by
        rw [← y.num_div_denom]
        change algebraMap k[X] (RatFunc k) n / algebraMap k[X] (RatFunc k) N = 0
        rw [hn0, map_zero, zero_div]
      have hy_const : IsConst y := ⟨0, by rw [hy0, map_zero]⟩
      have hN_unit : IsUnit N := by
        rcases hnN with ⟨a, b, hab⟩
        rw [hn0, mul_zero, zero_add] at hab
        exact isUnit_iff_exists_inv'.mpr ⟨b, hab⟩
      have hN_deg0 : N.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hN_unit
      have he₀_deg0 : e₀.natDegree = 0 := by
        rw [hN_eq, Polynomial.natDegree_pow] at hN_deg0
        omega
      have hM_deg0 : M.natDegree = 0 := by
        rw [hM_eq, Polynomial.natDegree_pow, he₀_deg0, mul_zero]
      have hm_deg0 : m.natDegree = 0 := by
        have hm3 : m ^ 3 = -(e₀ ^ 6) := by
          linear_combination heqn_e₀.trans (by rw [hn0, sq, mul_zero])
        have hdeg := congrArg Polynomial.natDegree hm3
        rw [Polynomial.natDegree_pow, Polynomial.natDegree_neg, Polynomial.natDegree_pow,
          he₀_deg0, mul_zero] at hdeg
        omega
      exact ⟨isConst_of_natDegree_num_denom_eq_zero hm_deg0 hM_deg0, hy_const⟩
    · have hme₀ : IsCoprime m e₀ := by
        have hm_e₀2 : IsCoprime m (e₀ ^ 2) := hM_eq ▸ hmM
        exact (IsCoprime.pow_right_iff (by decide : 0 < 2)).mp hm_e₀2
      have hch3 : ¬ ringChar k ∣ 3 := fun h ↦ chk (h.trans ⟨2, rfl⟩)
      have hch2 : ¬ ringChar k ∣ 2 := fun h ↦ chk (h.trans ⟨3, rfl⟩)
      have hfc_eq :
          C (1 : k) * m ^ 3 + C (1 : k) * e₀ ^ 6 + C (-1 : k) * n ^ 2 = 0 := by
        simp only [map_one, map_neg, one_mul, neg_one_mul]
        linear_combination heqn_e₀
      obtain ⟨hm_deg0, he₀_deg0, hn_deg0⟩ :=
        flt_catalan (by decide : 0 < 3) (by decide : 0 < 6) (by decide : 0 < 2)
          (by decide : 6 * 2 + 2 * 3 + 3 * 6 ≤ 3 * 6 * 2)
          hch3 chk hch2 hm0 he₀ hn0 hme₀
          one_ne_zero one_ne_zero (neg_ne_zero.mpr one_ne_zero) hfc_eq
      have hM_deg0 : M.natDegree = 0 := by
        rw [hM_eq, Polynomial.natDegree_pow, he₀_deg0, mul_zero]
      have hN_deg0 : N.natDegree = 0 := by
        rw [hN_eq, Polynomial.natDegree_pow, he₀_deg0, mul_zero]
      exact ⟨isConst_of_natDegree_num_denom_eq_zero hm_deg0 hM_deg0,
        isConst_of_natDegree_num_denom_eq_zero hn_deg0 hN_deg0⟩

/-- Intended-domain witness for `no_parametrization_y2_x3_1` over $\mathbb{Q}$: the point
$(x, y) = (2, 3) \in \mathbb{Q}(t)^2$ satisfies $y^2 = x^3 + 1$ with $\mathrm{char}(\mathbb{Q})
\nmid 6$ and constant coordinates. -/
theorem no_parametrization_y2_x3_1_rat_witness :
    ¬ ringChar ℚ ∣ 6 ∧
      (RatFunc.C (3 : ℚ)) ^ 2 = (RatFunc.C (2 : ℚ)) ^ 3 + 1 ∧
      IsConst (RatFunc.C (2 : ℚ)) ∧ IsConst (RatFunc.C (3 : ℚ)) := by
  refine ⟨by rw [ringChar.eq_zero]; decide, ?_, isConst_C 2, isConst_C 3⟩
  rw [← map_pow, ← map_pow, ← map_one RatFunc.C, ← map_add]
  norm_num

end EllipticCurve

/-! ### Section 6.3: Non-Coprime Mason--Stothers and Davenport's Theorem -/

section Davenport

variable {k : Type*} [Field k]

/-- **Non-Coprime Variant of the Mason--Stothers Theorem**: over any field $k$ of characteristic
zero, for any nonzero polynomials $a, b, c \in k[X]$ satisfying $a + b + c = 0$, either
$a, b, c \in k$ ($\deg a = \deg b = \deg c = 0$) or
$\max\{\deg(a), \deg(b), \deg(c)\} + 1 \le
\deg(\mathrm{rad}(a)) + \deg(\mathrm{rad}(b)) + \deg(c)$. -/
theorem abc'_char0 [CharZero k] [DecidableEq k]
    {a b c : k[X]} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hsum : a + b + c = 0) :
    (a.natDegree = 0 ∧ b.natDegree = 0 ∧ c.natDegree = 0) ∨
      max₃ a.natDegree b.natDegree c.natDegree + 1 ≤
        (UniqueFactorizationMonoid.radical a).natDegree +
          (UniqueFactorizationMonoid.radical b).natDegree + c.natDegree := by
  set d := EuclideanDomain.gcd a b
  have hd_a : d ∣ a := EuclideanDomain.gcd_dvd_left a b
  have hd_b : d ∣ b := EuclideanDomain.gcd_dvd_right a b
  have hd : d ≠ 0 := fun h ↦ ha (zero_dvd_iff.mp (h ▸ hd_a))
  have hd_c : d ∣ c := by
    have hc_eq : c = -(a + b) := by linear_combination hsum
    rw [hc_eq, dvd_neg]
    exact dvd_add hd_a hd_b
  obtain ⟨a₀, ha_eq⟩ := hd_a
  obtain ⟨b₀, hb_eq⟩ := hd_b
  obtain ⟨c₀, hc_eq⟩ := hd_c
  have ha₀ : a₀ ≠ 0 := right_ne_zero_of_mul (ha_eq ▸ ha)
  have hb₀ : b₀ ≠ 0 := right_ne_zero_of_mul (hb_eq ▸ hb)
  have hc₀ : c₀ ≠ 0 := right_ne_zero_of_mul (hc_eq ▸ hc)
  have hsum₀ : a₀ + b₀ + c₀ = 0 := by
    apply mul_left_cancel₀ hd
    rw [mul_add, mul_add, mul_zero, ← ha_eq, ← hb_eq, ← hc_eq, hsum]
  have hab_bezout : d = a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b :=
    EuclideanDomain.gcd_eq_gcd_ab a b
  have hab₀ : IsCoprime a₀ b₀ := ⟨EuclideanDomain.gcdA a b, EuclideanDomain.gcdB a b, by
    apply mul_left_cancel₀ hd
    calc d * (EuclideanDomain.gcdA a b * a₀ + EuclideanDomain.gcdB a b * b₀)
        = d * a₀ * EuclideanDomain.gcdA a b + d * b₀ * EuclideanDomain.gcdB a b := by ring
      _ = a * EuclideanDomain.gcdA a b + b * EuclideanDomain.gcdB a b := by rw [← ha_eq, ← hb_eq]
      _ = d * 1 := by rw [← hab_bezout, mul_one]⟩
  have hdeg_a : a.natDegree = d.natDegree + a₀.natDegree := by
    rw [ha_eq, Polynomial.natDegree_mul hd ha₀]
  have hdeg_b : b.natDegree = d.natDegree + b₀.natDegree := by
    rw [hb_eq, Polynomial.natDegree_mul hd hb₀]
  have hdeg_c : c.natDegree = d.natDegree + c₀.natDegree := by
    rw [hc_eq, Polynomial.natDegree_mul hd hc₀]
  have ha₀_dvd_a : a₀ ∣ a := ⟨d, by rw [mul_comm, ← ha_eq]⟩
  have hb₀_dvd_b : b₀ ∣ b := ⟨d, by rw [mul_comm, ← hb_eq]⟩
  have hrad_a₀_le : (UniqueFactorizationMonoid.radical a₀).natDegree ≤
      (UniqueFactorizationMonoid.radical a).natDegree :=
    Polynomial.natDegree_le_of_dvd
      (UniqueFactorizationMonoid.radical_dvd_radical ha₀_dvd_a ha)
      UniqueFactorizationMonoid.radical_ne_zero
  have hrad_b₀_le : (UniqueFactorizationMonoid.radical b₀).natDegree ≤
      (UniqueFactorizationMonoid.radical b).natDegree :=
    Polynomial.natDegree_le_of_dvd
      (UniqueFactorizationMonoid.radical_dvd_radical hb₀_dvd_b hb)
      UniqueFactorizationMonoid.radical_ne_zero
  rcases abc ha₀ hb₀ hc₀ hab₀ hsum₀ with ⟨hda₀, hdb₀, hdc₀⟩ | hineq₀
  · have hda₀_deg : a₀.natDegree = 0 := derivative_eq_zero_iff_natDegree_eq_zero.mp hda₀
    have hdb₀_deg : b₀.natDegree = 0 := derivative_eq_zero_iff_natDegree_eq_zero.mp hdb₀
    have hdc₀_deg : c₀.natDegree = 0 := derivative_eq_zero_iff_natDegree_eq_zero.mp hdc₀
    rcases eq_or_ne d.natDegree 0 with hd0 | hd_pos
    · left
      omega
    · right
      have hd1 : 1 ≤ (UniqueFactorizationMonoid.radical d).natDegree :=
        one_le_natDegree_radical (by omega)
      have hrad_d_le : (UniqueFactorizationMonoid.radical d).natDegree ≤
          (UniqueFactorizationMonoid.radical a).natDegree :=
        Polynomial.natDegree_le_of_dvd
          (UniqueFactorizationMonoid.radical_dvd_radical ⟨a₀, ha_eq⟩ ha)
          UniqueFactorizationMonoid.radical_ne_zero
      rw [max₃_def]
      omega
  · right
    have hrad_prod_dvd :
        UniqueFactorizationMonoid.radical (a₀ * b₀ * c₀) ∣
          UniqueFactorizationMonoid.radical a₀ * UniqueFactorizationMonoid.radical b₀ *
            UniqueFactorizationMonoid.radical c₀ :=
      UniqueFactorizationMonoid.radical_mul_dvd.trans
        (mul_dvd_mul_right UniqueFactorizationMonoid.radical_mul_dvd _)
    have hrad_prod_ne : UniqueFactorizationMonoid.radical a₀ *
        UniqueFactorizationMonoid.radical b₀ * UniqueFactorizationMonoid.radical c₀ ≠ 0 :=
      mul_ne_zero (mul_ne_zero UniqueFactorizationMonoid.radical_ne_zero
        UniqueFactorizationMonoid.radical_ne_zero) UniqueFactorizationMonoid.radical_ne_zero
    have hrad_abc_le :
        (UniqueFactorizationMonoid.radical (a₀ * b₀ * c₀)).natDegree ≤
          (UniqueFactorizationMonoid.radical a₀).natDegree +
            (UniqueFactorizationMonoid.radical b₀).natDegree +
              (UniqueFactorizationMonoid.radical c₀).natDegree := by
      refine (Polynomial.natDegree_le_of_dvd hrad_prod_dvd hrad_prod_ne).trans ?_
      rw [Polynomial.natDegree_mul (mul_ne_zero UniqueFactorizationMonoid.radical_ne_zero
        UniqueFactorizationMonoid.radical_ne_zero) UniqueFactorizationMonoid.radical_ne_zero,
        Polynomial.natDegree_mul UniqueFactorizationMonoid.radical_ne_zero
          UniqueFactorizationMonoid.radical_ne_zero]
    have hrad_c₀_le : (UniqueFactorizationMonoid.radical c₀).natDegree ≤ c₀.natDegree :=
      natDegree_radical_le
    rw [max₃_def] at hineq₀ ⊢
    omega

/-- Positive-characteristic example for the non-coprime Mason--Stothers inequality: over any
field $k$ of prime characteristic $p$, the triple $(a, b, c) = (X^{p+1}, -X(1 + X)^p, X)$
satisfies $a \neq 0, b \neq 0, c \neq 0$ and $a + b + c = 0$ with
$\max\{\deg(a), \deg(b), \deg(c)\} = p + 1$ and
$\deg(\mathrm{rad}(a)) + \deg(\mathrm{rad}(b)) + \deg(c) = 4$. For every odd prime $p \ge 3$,
this violates the strict degree bound of `abc'_char0` (whereas at $p = 2$, $3 < 4$ still holds;
see `abc'_char2_claimed_example_satisfies_bound` and `abc'_char_p_counterexample_all_primes`). -/
theorem abc'_char_p_counterexample [DecidableEq k] {p : ℕ} [hp : Fact p.Prime] [CharP k p] :
    let a : k[X] := X ^ (p + 1)
    let b : k[X] := -X * (1 + X) ^ p
    let c : k[X] := X
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      a + b + c = 0 ∧
      max₃ a.natDegree b.natDegree c.natDegree = p + 1 ∧
      (UniqueFactorizationMonoid.radical a).natDegree +
        (UniqueFactorizationMonoid.radical b).natDegree + c.natDegree = 4 ∧
      (3 ≤ p → ¬ (max₃ a.natDegree b.natDegree c.natDegree + 1 ≤
        (UniqueFactorizationMonoid.radical a).natDegree +
          (UniqueFactorizationMonoid.radical b).natDegree + c.natDegree)) := by
  dsimp only
  have hp_pos : 0 < p := hp.out.pos
  have h1X_monic : (X + 1 : k[X]).Monic := by
    simpa only [map_one] using monic_X_add_C (1 : k)
  have h1X_ne : (1 + X : k[X]) ≠ 0 := by
    rw [add_comm]
    exact h1X_monic.ne_zero
  have ha_ne : (X : k[X]) ^ (p + 1) ≠ 0 := pow_ne_zero (p + 1) X_ne_zero
  have hb_ne : (-X * (1 + X) ^ p : k[X]) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr X_ne_zero) (pow_ne_zero p h1X_ne)
  have hpow : (1 + X : k[X]) ^ p = 1 + X ^ p := by
    rw [add_pow_char, one_pow]
  have hsum : (X : k[X]) ^ (p + 1) + -X * (1 + X) ^ p + X = 0 := by
    rw [hpow, pow_succ']
    ring
  have hdeg_a : ((X : k[X]) ^ (p + 1)).natDegree = p + 1 := natDegree_X_pow (p + 1)
  have hdeg_b : (-X * (1 + X) ^ p : k[X]).natDegree = p + 1 := by
    rw [Polynomial.natDegree_mul (neg_ne_zero.mpr X_ne_zero) (pow_ne_zero p h1X_ne),
      natDegree_neg, natDegree_X, Polynomial.natDegree_pow, add_comm (1 : k[X]) X,
      show (X + 1 : k[X]) = X + C 1 by simp, natDegree_X_add_C, mul_one, add_comm]
  have hmax : max₃ ((X : k[X]) ^ (p + 1)).natDegree (-X * (1 + X) ^ p : k[X]).natDegree
      (X : k[X]).natDegree = p + 1 := by
    rw [max₃_def, hdeg_a, hdeg_b, natDegree_X]
    omega
  have hrad_X : UniqueFactorizationMonoid.radical (X : k[X]) = X :=
    (UniqueFactorizationMonoid.radical_of_prime prime_X).trans monic_X.normalize_eq_self
  have hprime_X1 : Prime (X + 1 : k[X]) := by
    simpa only [sub_neg_eq_add, map_neg, map_one] using prime_X_sub_C (-1 : k)
  have hrad_X1 : UniqueFactorizationMonoid.radical (X + 1 : k[X]) = X + 1 :=
    (UniqueFactorizationMonoid.radical_of_prime hprime_X1).trans h1X_monic.normalize_eq_self
  have hrad_a : UniqueFactorizationMonoid.radical ((X : k[X]) ^ (p + 1)) = X := by
    rw [radical_pow X (by omega), hrad_X]
  have hcop0 : IsCoprime (X : k[X]) (X + 1) := ⟨-1, 1, by ring⟩
  have hcop_X : IsCoprime (-X : k[X]) ((X + 1) ^ p) := hcop0.pow_right.neg_left
  have hrad_b : UniqueFactorizationMonoid.radical (-X * (1 + X) ^ p : k[X]) = X * (X + 1) := by
    rw [add_comm (1 : k[X]) X, radical_mul hcop_X, radical_neg,
      radical_pow (X + 1) hp_pos, hrad_X, hrad_X1]
  have hdeg_rad_b :
      (UniqueFactorizationMonoid.radical (-X * (1 + X) ^ p : k[X])).natDegree = 2 := by
    rw [hrad_b, Polynomial.natDegree_mul X_ne_zero h1X_monic.ne_zero, natDegree_X,
      show (X + 1 : k[X]) = X + C 1 by simp, natDegree_X_add_C]
  have hrhs :
      (UniqueFactorizationMonoid.radical ((X : k[X]) ^ (p + 1))).natDegree +
        (UniqueFactorizationMonoid.radical (-X * (1 + X) ^ p : k[X])).natDegree +
          (X : k[X]).natDegree = 4 := by
    rw [hrad_a, natDegree_X, hdeg_rad_b]
  refine ⟨ha_ne, hb_ne, X_ne_zero, hsum, hmax, hrhs, fun hp3 ↦ ?_⟩
  omega

/-- Characteristic-$2$ boundary check: over any field of characteristic $2$, the triple
$(X^3, -X(1 + X)^2, X)$ satisfies $\max\{\deg(a), \deg(b), \deg(c)\} = 3 < 4 =
\deg(\mathrm{rad}(a)) + \deg(\mathrm{rad}(b)) + \deg(c)$, so it satisfies the `abc'_char0`
inequality rather than violating it. -/
theorem abc'_char2_claimed_example_satisfies_bound [DecidableEq k] [CharP k 2] :
    let a : k[X] := X ^ (2 + 1)
    let b : k[X] := -X * (1 + X) ^ 2
    let c : k[X] := X
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a + b + c = 0 ∧
      max₃ a.natDegree b.natDegree c.natDegree + 1 ≤
        (UniqueFactorizationMonoid.radical a).natDegree +
          (UniqueFactorizationMonoid.radical b).natDegree + c.natDegree := by
  have h := abc'_char_p_counterexample (k := k) (p := 2)
  dsimp only at h ⊢
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, by omega⟩

/-- Positive-characteristic counterexample to the non-coprime Mason--Stothers bound valid for
every prime $p$ (including $p = 2$): over any field $k$ of prime characteristic $p$, the
non-coprime triple $(a, b, c) = (X^{p^2 + 1}, -X(1 + X)^{p^2}, X)$ satisfies $a, b, c \neq 0$,
$a + b + c = 0$, $X \mid a, b, c$, $\max\{\deg(a), \deg(b), \deg(c)\} = p^2 + 1 \ge 5$, and
$\deg(\mathrm{rad}(a)) + \deg(\mathrm{rad}(b)) + \deg(c) = 4$, strictly violating the
`abc'_char0` inequality for every prime $p$. -/
theorem abc'_char_p_counterexample_all_primes [DecidableEq k] {p : ℕ} [hp : Fact p.Prime]
    [CharP k p] :
    let a : k[X] := X ^ (p ^ 2 + 1)
    let b : k[X] := -X * (1 + X) ^ (p ^ 2)
    let c : k[X] := X
    a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧
      a + b + c = 0 ∧
      ¬ (a.natDegree = 0 ∧ b.natDegree = 0 ∧ c.natDegree = 0) ∧
      max₃ a.natDegree b.natDegree c.natDegree = p ^ 2 + 1 ∧
      (UniqueFactorizationMonoid.radical a).natDegree +
        (UniqueFactorizationMonoid.radical b).natDegree + c.natDegree = 4 ∧
      ¬ (max₃ a.natDegree b.natDegree c.natDegree + 1 ≤
        (UniqueFactorizationMonoid.radical a).natDegree +
          (UniqueFactorizationMonoid.radical b).natDegree + c.natDegree) := by
  dsimp only
  have hp2 : 2 ≤ p := hp.out.two_le
  have hp2_pos : 0 < p ^ 2 := by positivity
  have h1X_monic : (X + 1 : k[X]).Monic := by
    simpa only [map_one] using monic_X_add_C (1 : k)
  have h1X_ne : (1 + X : k[X]) ≠ 0 := by
    rw [add_comm]
    exact h1X_monic.ne_zero
  have ha_ne : (X : k[X]) ^ (p ^ 2 + 1) ≠ 0 := pow_ne_zero (p ^ 2 + 1) X_ne_zero
  have hb_ne : (-X * (1 + X) ^ (p ^ 2) : k[X]) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr X_ne_zero) (pow_ne_zero (p ^ 2) h1X_ne)
  have hpow : (1 + X : k[X]) ^ (p ^ 2) = 1 + X ^ (p ^ 2) := by
    rw [sq, pow_mul, add_pow_char, one_pow, add_pow_char, one_pow, ← pow_mul]
  have hsum : (X : k[X]) ^ (p ^ 2 + 1) + -X * (1 + X) ^ (p ^ 2) + X = 0 := by
    rw [hpow, pow_succ']
    ring
  have hdeg_a : ((X : k[X]) ^ (p ^ 2 + 1)).natDegree = p ^ 2 + 1 := natDegree_X_pow (p ^ 2 + 1)
  have hdeg_b : (-X * (1 + X) ^ (p ^ 2) : k[X]).natDegree = p ^ 2 + 1 := by
    rw [Polynomial.natDegree_mul (neg_ne_zero.mpr X_ne_zero) (pow_ne_zero (p ^ 2) h1X_ne),
      natDegree_neg, natDegree_X, Polynomial.natDegree_pow, add_comm (1 : k[X]) X,
      show (X + 1 : k[X]) = X + C 1 by simp, natDegree_X_add_C, mul_one, add_comm]
  have hmax : max₃ ((X : k[X]) ^ (p ^ 2 + 1)).natDegree (-X * (1 + X) ^ (p ^ 2) : k[X]).natDegree
      (X : k[X]).natDegree = p ^ 2 + 1 := by
    rw [max₃_def, hdeg_a, hdeg_b, natDegree_X]
    omega
  have hrad_X : UniqueFactorizationMonoid.radical (X : k[X]) = X :=
    (UniqueFactorizationMonoid.radical_of_prime prime_X).trans monic_X.normalize_eq_self
  have hprime_X1 : Prime (X + 1 : k[X]) := by
    simpa only [sub_neg_eq_add, map_neg, map_one] using prime_X_sub_C (-1 : k)
  have hrad_X1 : UniqueFactorizationMonoid.radical (X + 1 : k[X]) = X + 1 :=
    (UniqueFactorizationMonoid.radical_of_prime hprime_X1).trans h1X_monic.normalize_eq_self
  have hrad_a : UniqueFactorizationMonoid.radical ((X : k[X]) ^ (p ^ 2 + 1)) = X := by
    rw [radical_pow X (by omega), hrad_X]
  have hcop0 : IsCoprime (X : k[X]) (X + 1) := ⟨-1, 1, by ring⟩
  have hcop_X : IsCoprime (-X : k[X]) ((X + 1) ^ (p ^ 2)) := hcop0.pow_right.neg_left
  have hrad_b : UniqueFactorizationMonoid.radical (-X * (1 + X) ^ (p ^ 2) : k[X]) =
      X * (X + 1) := by
    rw [add_comm (1 : k[X]) X, radical_mul hcop_X, radical_neg,
      radical_pow (X + 1) hp2_pos, hrad_X, hrad_X1]
  have hdeg_rad_b :
      (UniqueFactorizationMonoid.radical (-X * (1 + X) ^ (p ^ 2) : k[X])).natDegree = 2 := by
    rw [hrad_b, Polynomial.natDegree_mul X_ne_zero h1X_monic.ne_zero, natDegree_X,
      show (X + 1 : k[X]) = X + C 1 by simp, natDegree_X_add_C]
  have hrhs :
      (UniqueFactorizationMonoid.radical ((X : k[X]) ^ (p ^ 2 + 1))).natDegree +
        (UniqueFactorizationMonoid.radical (-X * (1 + X) ^ (p ^ 2) : k[X])).natDegree +
          (X : k[X]).natDegree = 4 := by
    rw [hrad_a, natDegree_X, hdeg_rad_b]
  have h4_le_p2 : 4 ≤ p ^ 2 := by nlinarith
  refine ⟨ha_ne, hb_ne, X_ne_zero, hsum, fun h ↦ by omega, hmax, hrhs, ?_⟩
  omega

/-- **Davenport's Theorem**: over a field $k$ of characteristic zero, let $a, b \in k[X]$ be
non-constant polynomials ($\deg a > 0$, $\deg b > 0$) such that $a^3 - b^2 \neq 0$. Then
$\deg(a) + 2 \le 2 \deg(a^3 - b^2)$. -/
theorem davenport [CharZero k]
    {a b : k[X]} (ha : a.natDegree > 0) (hb : b.natDegree > 0)
    (hnz : a ^ 3 - b ^ 2 ≠ 0) :
    a.natDegree + 2 ≤ 2 * (a ^ 3 - b ^ 2).natDegree := by
  classical
  have ha0 : a ≠ 0 := fun h ↦ by simp [h] at ha
  have hb0 : b ≠ 0 := fun h ↦ by simp [h] at hb
  have ha3 : -a ^ 3 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 ha0)
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb0
  have hsum : -a ^ 3 + b ^ 2 + (a ^ 3 - b ^ 2) = 0 := by ring
  rcases abc'_char0 ha3 hb2 hnz hsum with ⟨hdeg0, _, _⟩ | hineq
  · rw [natDegree_neg, Polynomial.natDegree_pow] at hdeg0
    omega
  · rw [max₃_def, natDegree_neg, Polynomial.natDegree_pow, Polynomial.natDegree_pow,
      radical_neg, radical_pow a (by decide : 0 < 3),
      radical_pow b (by decide : 0 < 2)] at hineq
    have hra : (UniqueFactorizationMonoid.radical a).natDegree ≤ a.natDegree := natDegree_radical_le
    have hrb : (UniqueFactorizationMonoid.radical b).natDegree ≤ b.natDegree := natDegree_radical_le
    omega

/-- Rational half-degree formulation of Davenport's theorem: over a field $k$ of characteristic
zero, non-constant polynomials $a, b \in k[X]$ with $a^3 \neq b^2$ satisfy
$\frac{1}{2}\deg(a) + 1 \le \deg(a^3 - b^2)$ in $\mathbb{Q}$. -/
theorem davenport_rat_ineq [CharZero k]
    {a b : k[X]} (ha : a.natDegree > 0) (hb : b.natDegree > 0)
    (hnz : a ^ 3 ≠ b ^ 2) :
    (a.natDegree : ℚ) / 2 + 1 ≤ ((a ^ 3 - b ^ 2).natDegree : ℚ) := by
  have h := davenport ha hb (sub_ne_zero.mpr hnz)
  have hq : ((a.natDegree + 2 : ℕ) : ℚ) ≤ ((2 * (a ^ 3 - b ^ 2).natDegree : ℕ) : ℚ) := by
    exact_mod_cast h
  push_cast at hq
  linarith

/-- **Arbitrary-Characteristic Variant of Davenport's Theorem**: over any field $k$, if
$a, b \in k[X]$ are coprime polynomials with $a' \neq 0$ and $b' \neq 0$, then
$\deg(a) + 2 \le 2 \deg(a^3 - b^2)$. -/
theorem davenport' {a b : k[X]} (hab : IsCoprime a b)
    (haderiv : derivative a ≠ 0) (hbderiv : derivative b ≠ 0) :
    a.natDegree + 2 ≤ 2 * (a ^ 3 - b ^ 2).natDegree := by
  classical
  have ha0 : a ≠ 0 := fun h ↦ haderiv (by simp [h])
  have hb0 : b ≠ 0 := fun h ↦ hbderiv (by simp [h])
  have ha_deg : 0 < a.natDegree := by
    by_contra! h0
    obtain ⟨c, rfl⟩ := Polynomial.natDegree_eq_zero.mp (Nat.eq_zero_of_le_zero h0)
    exact haderiv Polynomial.derivative_C
  have ha3 : -a ^ 3 ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 3 ha0)
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb0
  have hnz : a ^ 3 - b ^ 2 ≠ 0 := by
    intro h0
    have heq : a ^ 3 = b ^ 2 := sub_eq_zero.mp h0
    have hcop32 : IsCoprime (a ^ 3) (b ^ 2) := hab.pow
    rw [← heq] at hcop32
    have hu : IsUnit a := (isUnit_pow_iff (by decide : 3 ≠ 0)).mp (isCoprime_self.mp hcop32)
    have hdeg0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  have hsum : -a ^ 3 + b ^ 2 + (a ^ 3 - b ^ 2) = 0 := by ring
  have hcop : IsCoprime (-a ^ 3) (b ^ 2) := hab.pow.neg_left
  rcases abc ha3 hb2 hnz hcop hsum with ⟨hda3, hdb2, _⟩ | hineq
  · exfalso
    rw [derivative_neg, neg_eq_zero,
      show (3 : ℕ) = 2 + 1 from rfl, derivative_pow_succ] at hda3
    rw [show (2 : ℕ) = 1 + 1 from rfl, derivative_pow_succ, pow_one] at hdb2
    have h21 : ((2 : ℕ) : k) + 1 = 3 := by norm_num
    have h11 : ((1 : ℕ) : k) + 1 = 2 := by norm_num
    rw [h21] at hda3
    rw [h11] at hdb2
    have h3_zero : (C (3 : k) : k[X]) = 0 :=
      ((mul_eq_zero.mp hda3).resolve_right haderiv |> mul_eq_zero.mp).resolve_right
        (pow_ne_zero 2 ha0)
    have h2_zero : (C (2 : k) : k[X]) = 0 :=
      ((mul_eq_zero.mp hdb2).resolve_right hbderiv |> mul_eq_zero.mp).resolve_right hb0
    have h1_zero : (1 : k[X]) = 0 := by
      calc (1 : k[X]) = C (3 : k) - C (2 : k) := by
            rw [← map_sub]
            norm_num
        _ = 0 := by rw [h3_zero, h2_zero, sub_self]
    exact one_ne_zero h1_zero
  · have hrad_prod_dvd :
        UniqueFactorizationMonoid.radical (-a ^ 3 * b ^ 2 * (a ^ 3 - b ^ 2)) ∣
          UniqueFactorizationMonoid.radical (-a ^ 3) * UniqueFactorizationMonoid.radical (b ^ 2) *
            UniqueFactorizationMonoid.radical (a ^ 3 - b ^ 2) :=
      UniqueFactorizationMonoid.radical_mul_dvd.trans
        (mul_dvd_mul_right UniqueFactorizationMonoid.radical_mul_dvd _)
    have hrad_prod_ne :
        UniqueFactorizationMonoid.radical (-a ^ 3) * UniqueFactorizationMonoid.radical (b ^ 2) *
          UniqueFactorizationMonoid.radical (a ^ 3 - b ^ 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero UniqueFactorizationMonoid.radical_ne_zero
        UniqueFactorizationMonoid.radical_ne_zero) UniqueFactorizationMonoid.radical_ne_zero
    have hrad_le :
        (UniqueFactorizationMonoid.radical (-a ^ 3 * b ^ 2 * (a ^ 3 - b ^ 2))).natDegree ≤
          (UniqueFactorizationMonoid.radical a).natDegree +
            (UniqueFactorizationMonoid.radical b).natDegree + (a ^ 3 - b ^ 2).natDegree := by
      have h1 := Polynomial.natDegree_le_of_dvd hrad_prod_dvd hrad_prod_ne
      rw [Polynomial.natDegree_mul (mul_ne_zero UniqueFactorizationMonoid.radical_ne_zero
        UniqueFactorizationMonoid.radical_ne_zero) UniqueFactorizationMonoid.radical_ne_zero,
        Polynomial.natDegree_mul UniqueFactorizationMonoid.radical_ne_zero
          UniqueFactorizationMonoid.radical_ne_zero,
        radical_neg, radical_pow a (by decide : 0 < 3),
        radical_pow b (by decide : 0 < 2)] at h1
      have hc : (UniqueFactorizationMonoid.radical (a ^ 3 - b ^ 2)).natDegree ≤
          (a ^ 3 - b ^ 2).natDegree := natDegree_radical_le
      omega
    have hra : (UniqueFactorizationMonoid.radical a).natDegree ≤ a.natDegree := natDegree_radical_le
    have hrb : (UniqueFactorizationMonoid.radical b).natDegree ≤ b.natDegree := natDegree_radical_le
    rw [max₃_def, natDegree_neg, Polynomial.natDegree_pow, Polynomial.natDegree_pow] at hineq
    omega

/-- Characteristic-$2$ counterexample to Davenport's inequality without coprimality or derivative
hypotheses: over $k = \mathbb{F}_2$ (`ZMod 2`), the non-constant polynomials $a = X^4$ and
$b = X^6 + X$ satisfy $a^3 - b^2 = X^2 \neq 0$ with $\deg(a) = 4$, $\deg(b) = 6$, and
$\deg(a^3 - b^2) = 2$, violating $\deg(a) + 2 \le 2 \deg(a^3 - b^2)$ ($6 > 4$). -/
theorem davenport_zmod2_counterexample :
    let a : (ZMod 2)[X] := X ^ 4
    let b : (ZMod 2)[X] := X ^ 6 + X
    a.natDegree = 4 ∧ b.natDegree = 6 ∧
      a ^ 3 - b ^ 2 = X ^ 2 ∧
      a ^ 3 - b ^ 2 ≠ 0 ∧
      (a ^ 3 - b ^ 2).natDegree = 2 ∧
      ¬ (a.natDegree + 2 ≤ 2 * (a ^ 3 - b ^ 2).natDegree) := by
  dsimp only
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdeg_a : ((X : (ZMod 2)[X]) ^ 4).natDegree = 4 := natDegree_X_pow 4
  have hdeg_b : ((X : (ZMod 2)[X]) ^ 6 + X).natDegree = 6 := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow 6
    · rw [natDegree_X, natDegree_X_pow]
      decide
  have hdiff : ((X : (ZMod 2)[X]) ^ 4) ^ 3 - (X ^ 6 + X) ^ 2 = X ^ 2 := by
    have h2 : (2 : (ZMod 2)[X]) = 0 := CharP.cast_eq_zero (ZMod 2)[X] 2
    calc ((X : (ZMod 2)[X]) ^ 4) ^ 3 - (X ^ 6 + X) ^ 2
        = X ^ 2 - 2 * X ^ 7 - 2 * X ^ 2 := by ring
      _ = X ^ 2 := by rw [h2]; ring
  have hX2_ne : ((X : (ZMod 2)[X]) ^ 2) ≠ 0 := pow_ne_zero 2 X_ne_zero
  have hdeg_diff : (((X : (ZMod 2)[X]) ^ 4) ^ 3 - (X ^ 6 + X) ^ 2).natDegree = 2 := by
    rw [hdiff, natDegree_X_pow]
  refine ⟨hdeg_a, hdeg_b, hdiff, hdiff ▸ hX2_ne, hdeg_diff, ?_⟩
  omega

/-- Sharpness witness for Davenport's theorem over $\mathbb{Q}[X]$: the coprime polynomials
$a = X^2 + 2$ and $b = X^3 + 3X$ in $\mathbb{Q}[X]$ have $a' \neq 0$, $b' \neq 0$, and
$a^3 - b^2 = 3X^2 + 8 \neq 0$, attaining exact equality
$\deg(a) + 2 = 4 = 2 \deg(a^3 - b^2)$ in both `davenport` and `davenport'`. -/
theorem davenport_rat_sharpness_witness :
    let a : ℚ[X] := X ^ 2 + C 2
    let b : ℚ[X] := X ^ 3 + C 3 * X
    a.natDegree = 2 ∧ b.natDegree = 3 ∧
      IsCoprime a b ∧
      derivative a ≠ 0 ∧ derivative b ≠ 0 ∧
      a ^ 3 - b ^ 2 = C 3 * X ^ 2 + C 8 ∧
      (a ^ 3 - b ^ 2).natDegree = 2 ∧
      a.natDegree + 2 = 2 * (a ^ 3 - b ^ 2).natDegree := by
  dsimp only
  have hdeg_a : (X ^ 2 + C (2 : ℚ)).natDegree = 2 := natDegree_X_pow_add_C
  have hdeg_b : (X ^ 3 + C (3 : ℚ) * X).natDegree = 3 := by
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · exact natDegree_X_pow 3
    · rw [natDegree_C_mul (by norm_num), natDegree_X, natDegree_X_pow]
      decide
  have hC2 : (C (2 : ℚ) : ℚ[X]) = 2 := map_ofNat C 2
  have hC3 : (C (3 : ℚ) : ℚ[X]) = 3 := map_ofNat C 3
  have hC8 : (C (8 : ℚ) : ℚ[X]) = 8 := map_ofNat C 8
  have hcop : IsCoprime (X ^ 2 + C (2 : ℚ)) (X ^ 3 + C (3 : ℚ) * X) := by
    refine ⟨C (1 / 2 : ℚ) * X ^ 2 + C (1 / 2 : ℚ), -(C (1 / 2 : ℚ) * X), ?_⟩
    have hChalf : (C (1 / 2 : ℚ) : ℚ[X]) * 2 = 1 := by
      rw [← hC2, ← map_mul]
      norm_num
    rw [hC2, hC3]
    linear_combination hChalf
  have hda : derivative (X ^ 2 + C (2 : ℚ)) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 1) h
    simp at hc
  have hdb : derivative (X ^ 3 + C (3 : ℚ) * X) ≠ 0 := by
    intro h
    have hc := congrArg (fun p : ℚ[X] ↦ p.coeff 0) h
    simp at hc
  have hdiff : (X ^ 2 + C (2 : ℚ)) ^ 3 - (X ^ 3 + C (3 : ℚ) * X) ^ 2 =
      C (3 : ℚ) * X ^ 2 + C (8 : ℚ) := by
    rw [hC2, hC3, hC8]
    ring
  have hdeg_diff : ((X ^ 2 + C (2 : ℚ)) ^ 3 - (X ^ 3 + C (3 : ℚ) * X) ^ 2).natDegree = 2 := by
    rw [hdiff, natDegree_add_eq_left_of_natDegree_lt]
    · rw [natDegree_C_mul (by norm_num), natDegree_X_pow]
    · rw [natDegree_C, natDegree_C_mul (by norm_num), natDegree_X_pow]
      decide
  refine ⟨hdeg_a, hdeg_b, hcop, hda, hdb, hdiff, hdeg_diff, ?_⟩
  omega

end Davenport

end Papers.arxiv_2408_15180
