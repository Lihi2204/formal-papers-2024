module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Bispels, Muhammet Boran, Steven J.
   Miller, Eliel Sosis, Daniel Tsai, "$v$-Palindromes: An Analogy to the Palindromes",
   arXiv:2405.05267 (v1), https://arxiv.org/abs/2405.05267v1. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Order.WithBot
public import Papers.arxiv_2405_05267.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.Ring

/-!
# Periodic Repeated Concatenations and Infinitude of $v$-Palindromes

This module formalizes Section 3 of Bispels, Boran, Miller, Sosis, and Tsai,
*$v$-Palindromes: An Analogy to the Palindromes* (`arXiv:2405.05267v1`), extending Tsai's
base-ten periodicity and fundamental-period results to arbitrary bases $b \ge 2$ and deducing that
any base admitting at least one $v$-palindrome contains infinitely many:

- **Divisor indicator $I_a$** (`divIndicator`): indicator function of $a\mathbb{Z}$ on
  $\mathbb{Z}$, together with its basic evaluation and periodicity properties.
- **Periodicity of repeated concatenations** (`exists_period_repeatConcat_mem_vPalindromes`):
  for $b \ge 2$, $b \nmid n$, and $n \ne r_b(n)$, membership $n(k)_b \in \mathbb{V}_b$ is
  eventually periodic in $k \ge 1$ with some period $\omega \ge 1$, proved via $p$-adic orders of
  $b^L$ modulo prime powers dividing $(b^L - 1)\,\mathrm{repunit}(b^L, k)$.
- **Fundamental period $\omega_0(n)_b$ and minimal repeat count $c(n)_b$** (`minRepeatPeriod`,
  `minRepeatConcat`), together with the indicator $I^n_b$ on $\mathbb{N}$ (`repeatIndicator`) and
  its unique periodic extension $I^n_b : \mathbb{Z} \to \mathbb{Z}$ (`assocPeriodicFn`,
  `assocPeriodicFn_unique`).
- **Divisor-indicator expansion and exact formulas for $\omega_0(n)_b$ and $c(n)_b$**
  (`assocPeriodicFn_eq_sum_divIndicator`, `minRepeatPeriod_and_minRepeatConcat_of_sum_divIndicator`,
  `minRepeatPeriod_eq_lcm`, `minRepeatConcat_eq_ite`): Möbius inversion expresses $I^n_b$ as a
  strictly increasing $\mathbb{Z}$-linear combination $\sum_{i=1}^u \lambda_i I_{a_i}$
  ($\lambda_i \ne 0$), from which root-of-unity orthogonality yields
  $\omega_0(n)_b = \mathrm{lcm}(a_1, \ldots, a_u)$ and $c(n)_b = a_1$ (or $\infty$ when $u = 0$).
- **One implies infinitely many** (`infinite_vPalindromes_of_nonempty`): if $\mathbb{V}_b$ is
  nonempty for $b \ge 2$, then $\mathbb{V}_b$ is infinite.

## Main declarations

- `Papers.arxiv_2405_05267.divIndicator`, `divIndicator_def`,
  `divIndicator_of_dvd`, `divIndicator_of_not_dvd`, `divIndicator_add_mul`.
- `Papers.arxiv_2405_05267.exists_period_repeatConcat_mem_vPalindromes`.
- `Papers.arxiv_2405_05267.minRepeatPeriod`, `minRepeatPeriod_def`,
  `minRepeatPeriod_pos`, `minRepeatPeriod_spec`.
- `Papers.arxiv_2405_05267.minRepeatConcat`, `minRepeatConcat_def`.
- `Papers.arxiv_2405_05267.repeatIndicator`, `repeatIndicator_def`.
- `Papers.arxiv_2405_05267.assocPeriodicFn`, `assocPeriodicFn_def`,
  `assocPeriodicFn_natCast`, `assocPeriodicFn_add_period`, `assocPeriodicFn_unique`.
- `Papers.arxiv_2405_05267.assocPeriodicFn_eq_sum_divIndicator`,
  `Papers.arxiv_2405_05267.minRepeatPeriod_and_minRepeatConcat_of_sum_divIndicator`,
  `Papers.arxiv_2405_05267.minRepeatPeriod_eq_lcm`,
  `Papers.arxiv_2405_05267.minRepeatConcat_eq_ite`.
- `Papers.arxiv_2405_05267.infinite_vPalindromes_of_nonempty`.

## Source correspondence

- `main.tex` (`arXiv:2405.05267v1`):
  - Section 3.1:
    `exists_period_repeatConcat_mem_vPalindromes`, `minRepeatPeriod`, `minRepeatConcat`.
  - Section 3.2: `repeatIndicator`, `assocPeriodicFn`,
    `assocPeriodicFn_unique`, `divIndicator`, `assocPeriodicFn_eq_sum_divIndicator`,
    `minRepeatPeriod_and_minRepeatConcat_of_sum_divIndicator`, `minRepeatPeriod_eq_lcm`,
    `minRepeatConcat_eq_ite`.
  - Section 3.3: `infinite_vPalindromes_of_nonempty`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_05267

open Finset Nat

/-! ### Subgroup Divisor Indicators $I_a$ -/

/-- Indicator function $I_a : \mathbb{Z} \to \mathbb{Z}$ of $a\mathbb{Z}$, returning `1` when
`(a : ℤ) ∣ k` and `0` otherwise. -/
def divIndicator (a : ℕ) (k : ℤ) : ℤ :=
  if (a : ℤ) ∣ k then 1 else 0

/-- Definitional expansion of `divIndicator`. -/
theorem divIndicator_def (a : ℕ) (k : ℤ) :
    divIndicator a k = if (a : ℤ) ∣ k then 1 else 0 :=
  rfl

/-- `divIndicator a k` equals `1` when `(a : ℤ) ∣ k`. -/
theorem divIndicator_of_dvd {a : ℕ} {k : ℤ} (h : (a : ℤ) ∣ k) : divIndicator a k = 1 := by
  rw [divIndicator_def, ite_eq_left h]

/-- `divIndicator a k` equals `0` when `¬ (a : ℤ) ∣ k`. -/
theorem divIndicator_of_not_dvd {a : ℕ} {k : ℤ} (h : ¬ (a : ℤ) ∣ k) : divIndicator a k = 0 := by
  rw [divIndicator_def, ite_eq_right h]

/-- `divIndicator a` is invariant under shifts by integer multiples of `a`. -/
theorem divIndicator_add_mul (a : ℕ) (k m : ℤ) :
    divIndicator a (k + (a : ℤ) * m) = divIndicator a k := by
  rw [divIndicator_def, divIndicator_def]
  have hdvd : (a : ℤ) ∣ k + (a : ℤ) * m ↔ (a : ℤ) ∣ k :=
    Int.dvd_add_left (dvd_mul_right (a : ℤ) m)
  simp only [hdvd]

private lemma divIndicator_eq_gcd_of_dvd {D d : ℕ} (hd : d ∣ D) (k : ℤ) :
    divIndicator d k = divIndicator d ((Nat.gcd k.natAbs D : ℕ) : ℤ) := by
  rw [divIndicator_def, divIndicator_def]
  have hiff : (d : ℤ) ∣ k ↔ (d : ℤ) ∣ ((Nat.gcd k.natAbs D : ℕ) : ℤ) := by
    rw [Int.natCast_dvd, Int.natCast_dvd_natCast, Nat.dvd_gcd_iff, and_iff_left hd]
  simp only [hiff]

/-! ### Prime-Power Repunit Valuations and Periodicity of $n(k)_b \in \mathbb{V}_b$ -/

private lemma factorizationSum_mul_eq_sum {x R : ℕ} {P : Finset ℕ} (hx : x ≠ 0) (hR : R ≠ 0)
    (hsub : x.primeFactors ⊆ P) :
    factorizationSum (x * R) =
      ∑ p ∈ P ∪ R.primeFactors, primeFactorTerm p (x.factorization p + R.factorization p) := by
  have hsupp : (x * R).factorization.support ⊆ P ∪ R.primeFactors := by
    rw [Nat.support_factorization, Nat.primeFactors_mul hx hR]
    exact Finset.union_subset_union_left hsub
  rw [factorizationSum_def,
    Finsupp.sum_of_support_subset _ hsupp _ (fun _ _ ↦ primeFactorTerm_zero _)]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Nat.factorization_mul hx hR, Finsupp.coe_add, Pi.add_apply]

private lemma factorizationSum_mul_sub_eq_sum_primeFactors {n m R : ℕ} (hn : n ≠ 0) (hm : m ≠ 0)
    (hR : R ≠ 0) :
    (factorizationSum (n * R) : ℤ) - (factorizationSum (m * R) : ℤ) =
      ∑ p ∈ n.primeFactors ∪ m.primeFactors,
        ((primeFactorTerm p (n.factorization p + R.factorization p) : ℤ) -
          (primeFactorTerm p (m.factorization p + R.factorization p) : ℤ)) := by
  rw [factorizationSum_mul_eq_sum (P := n.primeFactors ∪ m.primeFactors) hn hR
      Finset.subset_union_left,
    factorizationSum_mul_eq_sum (P := n.primeFactors ∪ m.primeFactors) hm hR
      Finset.subset_union_right]
  push_cast
  rw [← Finset.sum_sub_distrib]
  refine (Finset.sum_subset Finset.subset_union_left fun p hpS hpP ↦ ?_).symm
  have hpn : p ∉ n.primeFactors := fun h ↦ hpP (Finset.mem_union_left _ h)
  have hpm : p ∉ m.primeFactors := fun h ↦ hpP (Finset.mem_union_right _ h)
  have hfn : n.factorization p = 0 :=
    Finsupp.notMem_support_iff.mp (Nat.support_factorization n ▸ hpn)
  have hfm : m.factorization p = 0 :=
    Finsupp.notMem_support_iff.mp (Nat.support_factorization m ▸ hpm)
  rw [hfn, hfm, zero_add, sub_self]

private lemma primeFactorTerm_sub_eq_decomp (p a c e : ℕ) :
    (primeFactorTerm p (a + e) : ℤ) - (primeFactorTerm p (c + e) : ℤ) =
      ((primeFactorTerm p a : ℤ) - (primeFactorTerm p c : ℤ)) +
        (((primeFactorTerm p (a + 1) : ℤ) - (primeFactorTerm p (c + 1) : ℤ)) -
          ((primeFactorTerm p a : ℤ) - (primeFactorTerm p c : ℤ))) *
          (if 1 ≤ e then 1 else 0) +
        (((a : ℤ) - (c : ℤ)) -
          ((primeFactorTerm p (a + 1) : ℤ) - (primeFactorTerm p (c + 1) : ℤ))) *
          (if 2 ≤ e then 1 else 0) := by
  rcases e with _ | _ | e
  · simp
  · rw [ite_eq_left (by omega : 1 ≤ 1), ite_eq_right (by omega : ¬ 2 ≤ 1)]
    ring
  · rw [primeFactorTerm_of_two_le p (by omega : 2 ≤ a + (e + 2)),
      primeFactorTerm_of_two_le p (by omega : 2 ≤ c + (e + 2)),
      ite_eq_left (by omega : 1 ≤ e + 2), ite_eq_left (by omega : 2 ≤ e + 2)]
    push_cast
    ring

private lemma factorization_repunit_eq_zero_of_dvd {B p k : ℕ} (hp : p.Prime) (hk : 1 ≤ k)
    (hpB : p ∣ B) : (Nat.repunit B k).factorization p = 0 := by
  refine Nat.factorization_eq_zero_of_not_dvd fun hpk ↦ ?_
  have h1 : Nat.repunit B k ≡ 1 [MOD p] := Nat.repunit_modEq_one hk hpB
  have h0 : Nat.repunit B k ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpk
  exact hp.not_dvd_one (Nat.modEq_zero_iff_dvd.mp (h1.symm.trans h0))

private lemma le_factorization_repunit_iff {B p r k : ℕ} (hB : 2 ≤ B) (hp : p.Prime)
    (hk : 1 ≤ k) (hpB : ¬ p ∣ B) :
    1 ≤ orderOf (B : ZMod (p ^ ((B - 1).factorization p + r))) ∧
      (r ≤ (Nat.repunit B k).factorization p ↔
        orderOf (B : ZMod (p ^ ((B - 1).factorization p + r))) ∣ k) := by
  set s := (B - 1).factorization p
  set N := p ^ (s + r)
  have hN_pos : 0 < N := pow_pos hp.pos (s + r)
  have hN_nz : NeZero N := ⟨hN_pos.ne'⟩
  have hcop : B.Coprime N := ((hp.coprime_iff_not_dvd.mpr hpB).pow_left (s + r)).symm
  refine ⟨?_, ?_⟩
  · rw [Nat.succ_le_iff, ← ZMod.coe_unitOfCoprime B hcop, orderOf_units]
    exact (isOfFinOrder_of_finite (ZMod.unitOfCoprime B hcop)).orderOf_pos
  · have hrep_ne : Nat.repunit B k ≠ 0 := by
      have hpos := Nat.repunit_pos B hk
      omega
    have hB1 : B - 1 ≠ 0 := by omega
    have hdecomp : p ^ s * ordCompl[p] (B - 1) = B - 1 :=
      Nat.ordProj_mul_ordCompl_eq_self (B - 1) p
    have hcop_q : (p ^ r).Coprime (ordCompl[p] (B - 1)) :=
      (Nat.coprime_ordCompl hp hB1).pow_left r
    rw [← hp.pow_dvd_iff_le_factorization hrep_ne,
      ← hcop_q.dvd_mul_left,
      ← mul_dvd_mul_iff_left (pow_pos hp.pos s).ne', ← mul_assoc, hdecomp, ← pow_add,
      Nat.sub_one_mul_repunit B k,
      ← Nat.modEq_iff_dvd' (Nat.one_le_pow k B (by omega)),
      ← ZMod.natCast_eq_natCast_iff 1 (B ^ k) N, Nat.cast_one, Nat.cast_pow, eq_comm,
      orderOf_dvd_iff_pow_eq_one]

private lemma exists_dvd_sum_divIndicator_eq_sub {b n : ℕ} (hb : 2 ≤ b) (hdvd : ¬ b ∣ n) :
    ∃ (D : ℕ) (μ : ℕ → ℤ), 1 ≤ D ∧ ∀ k : ℕ, 1 ≤ k →
      (factorizationSum (repeatConcat b n k) : ℤ) -
        (factorizationSum (digitReverse b (repeatConcat b n k)) : ℤ) =
        ∑ d ∈ D.divisors, μ d * divIndicator d (k : ℤ) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact hdvd (dvd_zero b)
  have hm0 : digitReverse b n ≠ 0 := by
    intro h0
    exact not_dvd_digitReverse_of_not_dvd hb hdvd (h0 ▸ dvd_zero b)
  have hL : 1 ≤ (Nat.digits b n).length :=
    List.length_pos_iff_ne_nil.mpr (Nat.digits_ne_nil_iff_ne_zero.mpr hn0)
  set m := digitReverse b n
  set B := b ^ (Nat.digits b n).length
  have hB : 2 ≤ B := by
    calc
      2 ≤ b := hb
      _ = b ^ 1 := (pow_one b).symm
      _ ≤ b ^ (Nat.digits b n).length := Nat.pow_le_pow_right (by omega) hL
  set P := n.primeFactors ∪ m.primeFactors
  let o₁ : ℕ → ℕ := fun p ↦
    if p ∣ B then 1 else orderOf (B : ZMod (p ^ ((B - 1).factorization p + 1)))
  let o₂ : ℕ → ℕ := fun p ↦
    if p ∣ B then 1 else orderOf (B : ZMod (p ^ ((B - 1).factorization p + 2)))
  let γ₀ : ℕ → ℤ := fun p ↦
    (primeFactorTerm p (n.factorization p) : ℤ) - (primeFactorTerm p (m.factorization p) : ℤ)
  let γ₁ : ℕ → ℤ := fun p ↦
    if p ∣ B then 0
    else ((primeFactorTerm p (n.factorization p + 1) : ℤ) -
      (primeFactorTerm p (m.factorization p + 1) : ℤ)) - γ₀ p
  let γ₂ : ℕ → ℤ := fun p ↦
    if p ∣ B then 0
    else ((n.factorization p : ℤ) - (m.factorization p : ℤ)) -
      ((primeFactorTerm p (n.factorization p + 1) : ℤ) -
        (primeFactorTerm p (m.factorization p + 1) : ℤ))
  have ho_pos : ∀ p ∈ P, 1 ≤ o₁ p ∧ 1 ≤ o₂ p := by
    intro p hpP
    have hp : p.Prime := by
      rcases Finset.mem_union.mp hpP with hp1 | hp2
      · exact Nat.prime_of_mem_primeFactors hp1
      · exact Nat.prime_of_mem_primeFactors hp2
    by_cases hpB : p ∣ B
    · simp [o₁, o₂, hpB]
    · simp only [o₁, o₂, hpB, ↓reduceIte]
      exact ⟨(le_factorization_repunit_iff (r := 1) hB hp le_rfl hpB).1,
        (le_factorization_repunit_iff (r := 2) hB hp le_rfl hpB).1⟩
  let D : ℕ := P.lcm (fun p ↦ Nat.lcm (o₁ p) (o₂ p))
  have hD_pos : 1 ≤ D := by
    rw [Nat.succ_le_iff, Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
    intro p hpP
    obtain ⟨h1, h2⟩ := ho_pos p hpP
    exact Nat.lcm_ne_zero (by omega) (by omega)
  let μ : ℕ → ℤ := fun d ↦
    ∑ p ∈ P, ((if d = 1 then γ₀ p else 0) + (if d = o₁ p then γ₁ p else 0) +
      (if d = o₂ p then γ₂ p else 0))
  refine ⟨D, μ, hD_pos, fun k hk ↦ ?_⟩
  have hrep_ne : Nat.repunit B k ≠ 0 := by
    have hpos := Nat.repunit_pos B hk
    omega
  rw [digitReverse_repeatConcat hb hdvd hk, repeatConcat_eq_mul_repunit,
    repeatConcat_eq_mul_repunit, length_digits_digitReverse_of_not_dvd hb hdvd,
    factorizationSum_mul_sub_eq_sum_primeFactors hn0 hm0 hrep_ne]
  have hsum_eq :
      ∑ d ∈ D.divisors, μ d * divIndicator d (k : ℤ) =
        ∑ p ∈ P, (γ₀ p * divIndicator 1 (k : ℤ) + γ₁ p * divIndicator (o₁ p) (k : ℤ) +
          γ₂ p * divIndicator (o₂ p) (k : ℤ)) := by
    simp only [μ, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p hpP ↦ ?_
    have h1_mem : 1 ∈ D.divisors := Nat.mem_divisors.mpr ⟨one_dvd D, by omega⟩
    have ho₁_mem : o₁ p ∈ D.divisors := Nat.mem_divisors.mpr
      ⟨(Nat.dvd_lcm_left (o₁ p) (o₂ p)).trans (Finset.dvd_lcm hpP), by omega⟩
    have ho₂_mem : o₂ p ∈ D.divisors := Nat.mem_divisors.mpr
      ⟨(Nat.dvd_lcm_right (o₁ p) (o₂ p)).trans (Finset.dvd_lcm hpP), by omega⟩
    simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
      h1_mem, ho₁_mem, ho₂_mem, ↓reduceIte]
  rw [hsum_eq]
  refine Finset.sum_congr rfl fun p hpP ↦ ?_
  have hp : p.Prime := by
    rcases Finset.mem_union.mp hpP with hp1 | hp2
    · exact Nat.prime_of_mem_primeFactors hp1
    · exact Nat.prime_of_mem_primeFactors hp2
  rw [primeFactorTerm_sub_eq_decomp p (n.factorization p) (m.factorization p)
    ((Nat.repunit B k).factorization p)]
  have hdiv1 : divIndicator 1 (k : ℤ) = 1 := divIndicator_of_dvd (one_dvd _)
  rw [hdiv1, mul_one]
  by_cases hpB : p ∣ B
  · have hfz : (Nat.repunit B k).factorization p = 0 :=
      factorization_repunit_eq_zero_of_dvd hp hk hpB
    simp [γ₀, γ₁, γ₂, hpB, hfz]
  · have hiff1 := (le_factorization_repunit_iff (r := 1) hB hp hk hpB).2
    have hiff2 := (le_factorization_repunit_iff (r := 2) hB hp hk hpB).2
    have hdi1 : divIndicator (o₁ p) (k : ℤ) =
        if 1 ≤ (Nat.repunit B k).factorization p then 1 else 0 := by
      simp only [o₁, hpB, ↓reduceIte, divIndicator_def, Int.natCast_dvd_natCast, hiff1]
    have hdi2 : divIndicator (o₂ p) (k : ℤ) =
        if 2 ≤ (Nat.repunit B k).factorization p then 1 else 0 := by
      simp only [o₂, hpB, ↓reduceIte, divIndicator_def, Int.natCast_dvd_natCast, hiff2]
    simp only [γ₀, γ₁, γ₂, hpB, ↓reduceIte, hdi1, hdi2]

/-- For `2 ≤ b`, `¬ b ∣ n`, and `n ≠ digitReverse b n`, `repeatConcat b n k ∈ vPalindromes b` is
periodic for `k ≥ 1` with some positive period `ω ≥ 1`. -/
theorem exists_period_repeatConcat_mem_vPalindromes {b n : ℕ} (hb : 2 ≤ b)
    (hdvd : ¬ b ∣ n) (hne : n ≠ digitReverse b n) :
    ∃ ω : ℕ, 1 ≤ ω ∧ ∀ k : ℕ, 1 ≤ k →
      (repeatConcat b n k ∈ vPalindromes b ↔ repeatConcat b n (k + ω) ∈ vPalindromes b) := by
  obtain ⟨D, μ, hD_pos, hD_eq⟩ := exists_dvd_sum_divIndicator_eq_sub hb hdvd
  refine ⟨D, hD_pos, fun k hk ↦ ?_⟩
  have hkD : 1 ≤ k + D := by omega
  have hsum_eq :
      ∑ d ∈ D.divisors, μ d * divIndicator d ((k + D : ℕ) : ℤ) =
        ∑ d ∈ D.divisors, μ d * divIndicator d (k : ℤ) := by
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hdD : d ∣ D := Nat.dvd_of_mem_divisors hd
    have hsh : ((k + D : ℕ) : ℤ) = (k : ℤ) + (d : ℤ) * ((D / d : ℕ) : ℤ) := by
      rw [Nat.cast_add, ← Nat.cast_mul, Nat.mul_div_cancel' hdD]
    rw [hsh, divIndicator_add_mul]
  have hdiff_eq :
      (factorizationSum (repeatConcat b n (k + D)) : ℤ) -
        (factorizationSum (digitReverse b (repeatConcat b n (k + D))) : ℤ) =
        (factorizationSum (repeatConcat b n k) : ℤ) -
          (factorizationSum (digitReverse b (repeatConcat b n k)) : ℤ) := by
    rw [hD_eq (k + D) hkD, hsum_eq, ← hD_eq k hk]
  rw [mem_vPalindromes_iff, isVPalindrome_iff, mem_vPalindromes_iff, isVPalindrome_iff]
  refine ⟨fun ⟨_, _, _, hsum⟩ ↦ ⟨hb, not_dvd_repeatConcat hdvd hkD,
    repeatConcat_ne_digitReverse hb hdvd hne hkD, by omega⟩,
    fun ⟨_, _, _, hsum⟩ ↦ ⟨hb, not_dvd_repeatConcat hdvd hk,
      repeatConcat_ne_digitReverse hb hdvd hne hk, by omega⟩⟩

/-! ### Minimal Period $\omega_0(n)_b$, Minimal Repeat Count $c(n)_b$, and Function $I^n_b$ -/

/-- Minimal positive period $\omega_0(n)_b$ such that $n(k)_b \in \mathbb{V}_b \iff
n(k + \omega_0(n)_b)_b \in \mathbb{V}_b$ for all $k \ge 1$, or `0` if no such period exists. -/
noncomputable def minRepeatPeriod (b n : ℕ) : ℕ :=
  @dite _ (∃ ω : ℕ, 1 ≤ ω ∧ ∀ k : ℕ, 1 ≤ k →
      (repeatConcat b n k ∈ vPalindromes b ↔ repeatConcat b n (k + ω) ∈ vPalindromes b))
    (Classical.propDecidable _)
    (fun h ↦ @Nat.find _ (Classical.decPred _) h)
    (fun _ ↦ 0)

/-- Definitional expansion of `minRepeatPeriod`. -/
theorem minRepeatPeriod_def (b n : ℕ) :
    minRepeatPeriod b n =
      @dite _ (∃ ω : ℕ, 1 ≤ ω ∧ ∀ k : ℕ, 1 ≤ k →
          (repeatConcat b n k ∈ vPalindromes b ↔ repeatConcat b n (k + ω) ∈ vPalindromes b))
        (Classical.propDecidable _)
        (fun h ↦ @Nat.find _ (Classical.decPred _) h)
        (fun _ ↦ 0) :=
  rfl

/-- For `2 ≤ b`, `¬ b ∣ n`, and `n ≠ digitReverse b n`, `minRepeatPeriod b n` is at least `1`. -/
theorem minRepeatPeriod_pos {b n : ℕ} (hb : 2 ≤ b) (hdvd : ¬ b ∣ n)
    (hne : n ≠ digitReverse b n) : 1 ≤ minRepeatPeriod b n := by
  have hex := exists_period_repeatConcat_mem_vPalindromes hb hdvd hne
  rw [minRepeatPeriod_def, dite_eq_left hex]
  exact (@Nat.find_spec _ (Classical.decPred _) hex).1

/-- For `2 ≤ b`, `¬ b ∣ n`, `n ≠ digitReverse b n`, and `1 ≤ k`, `minRepeatPeriod b n` is a valid
period of `k ↦ repeatConcat b n k ∈ vPalindromes b`. -/
theorem minRepeatPeriod_spec {b n k : ℕ} (hb : 2 ≤ b) (hdvd : ¬ b ∣ n)
    (hne : n ≠ digitReverse b n) (hk : 1 ≤ k) :
    repeatConcat b n k ∈ vPalindromes b ↔
      repeatConcat b n (k + minRepeatPeriod b n) ∈ vPalindromes b := by
  have hex := exists_period_repeatConcat_mem_vPalindromes hb hdvd hne
  rw [minRepeatPeriod_def, dite_eq_left hex]
  exact (@Nat.find_spec _ (Classical.decPred _) hex).2 k hk

private lemma minRepeatPeriod_le_of_period {b n ω : ℕ} (hω : 1 ≤ ω)
    (hper : ∀ k : ℕ, 1 ≤ k →
      (repeatConcat b n k ∈ vPalindromes b ↔ repeatConcat b n (k + ω) ∈ vPalindromes b)) :
    minRepeatPeriod b n ≤ ω := by
  have hex : ∃ p : ℕ, 1 ≤ p ∧ ∀ k : ℕ, 1 ≤ k →
      (repeatConcat b n k ∈ vPalindromes b ↔ repeatConcat b n (k + p) ∈ vPalindromes b) :=
    ⟨ω, hω, hper⟩
  rw [minRepeatPeriod_def, dite_eq_left hex]
  exact @Nat.find_min' _ (Classical.decPred _) hex ω ⟨hω, hper⟩

/-- Minimal positive repeat count $c(n)_b \in \mathbb{N} \cup \{\infty\}$ for which $n(k)_b$ is a
base-`b` $v$-palindrome, or `⊤` if no $k \ge 1$ yields $n(k)_b \in \mathbb{V}_b$. -/
noncomputable def minRepeatConcat (b n : ℕ) : WithTop ℕ :=
  @dite _ (∃ k : ℕ, 1 ≤ k ∧ repeatConcat b n k ∈ vPalindromes b)
    (Classical.propDecidable _)
    (fun h ↦ (@Nat.find _ (Classical.decPred _) h : WithTop ℕ))
    (fun _ ↦ ⊤)

/-- Definitional expansion of `minRepeatConcat`. -/
theorem minRepeatConcat_def (b n : ℕ) :
    minRepeatConcat b n =
      @dite _ (∃ k : ℕ, 1 ≤ k ∧ repeatConcat b n k ∈ vPalindromes b)
        (Classical.propDecidable _)
        (fun h ↦ (@Nat.find _ (Classical.decPred _) h : WithTop ℕ))
        (fun _ ↦ ⊤) :=
  rfl

/-- Indicator function $I^n_b : \mathbb{N} \to \mathbb{Z}$ returning `1` when
$n(k)_b \in \mathbb{V}_b$ and `0` otherwise. -/
noncomputable def repeatIndicator (b n k : ℕ) : ℤ :=
  @ite _ (repeatConcat b n k ∈ vPalindromes b) (Classical.propDecidable _) 1 0

/-- Definitional expansion of `repeatIndicator`. -/
theorem repeatIndicator_def (b n k : ℕ) :
    repeatIndicator b n k =
      @ite _ (repeatConcat b n k ∈ vPalindromes b) (Classical.propDecidable _) 1 0 :=
  rfl

/-- Unique periodic extension $I^n_b : \mathbb{Z} \to \mathbb{Z}$ of `k ↦ repeatIndicator b n k`
(`k ≥ 1`), extended by `0` when no positive period exists. -/
noncomputable def assocPeriodicFn (b n : ℕ) (k : ℤ) : ℤ :=
  if minRepeatPeriod b n = 0 then 0
  else repeatIndicator b n (((k - 1) % (minRepeatPeriod b n : ℤ)).natAbs + 1)

/-- Definitional expansion of `assocPeriodicFn`. -/
theorem assocPeriodicFn_def (b n : ℕ) (k : ℤ) :
    assocPeriodicFn b n k =
      if minRepeatPeriod b n = 0 then 0
      else repeatIndicator b n (((k - 1) % (minRepeatPeriod b n : ℤ)).natAbs + 1) :=
  rfl

/-- `assocPeriodicFn b n` is periodic with period `minRepeatPeriod b n`. -/
theorem assocPeriodicFn_add_period (b n : ℕ) (k : ℤ) :
    assocPeriodicFn b n (k + (minRepeatPeriod b n : ℤ)) = assocPeriodicFn b n k := by
  rw [assocPeriodicFn_def, assocPeriodicFn_def]
  split_ifs with h0
  · rfl
  · have hmod :
        (k + (minRepeatPeriod b n : ℤ) - 1) % (minRepeatPeriod b n : ℤ) =
          (k - 1) % (minRepeatPeriod b n : ℤ) := by
      rw [show k + (minRepeatPeriod b n : ℤ) - 1 = k - 1 + (minRepeatPeriod b n : ℤ) by ring,
        Int.add_emod_right]
    rw [hmod]

private lemma repeatIndicator_add_mul_period {b n ω r : ℕ} (hr : 1 ≤ r)
    (hper : ∀ m : ℕ, 1 ≤ m →
      (repeatConcat b n m ∈ vPalindromes b ↔ repeatConcat b n (m + ω) ∈ vPalindromes b)) :
    ∀ q : ℕ, repeatIndicator b n (r + ω * q) = repeatIndicator b n r
  | 0 => by simp
  | q + 1 => by
    have h1 : 1 ≤ r + ω * q := by omega
    have hiff := hper (r + ω * q) h1
    rw [show r + ω * (q + 1) = r + ω * q + ω by ring,
      ← repeatIndicator_add_mul_period hr hper q,
      repeatIndicator_def, repeatIndicator_def, ← hiff]

/-- For `2 ≤ b`, `¬ b ∣ n`, `n ≠ digitReverse b n`, and `1 ≤ k`, `assocPeriodicFn b n (k : ℤ)`
agrees with `repeatIndicator b n k`. -/
theorem assocPeriodicFn_natCast {b n k : ℕ} (hb : 2 ≤ b) (hdvd : ¬ b ∣ n)
    (hne : n ≠ digitReverse b n) (hk : 1 ≤ k) :
    assocPeriodicFn b n (k : ℤ) = repeatIndicator b n k := by
  have hω_pos : 1 ≤ minRepeatPeriod b n := minRepeatPeriod_pos hb hdvd hne
  have hω_ne : minRepeatPeriod b n ≠ 0 := by omega
  rw [assocPeriodicFn_def, ite_eq_right hω_ne]
  have hk_sub : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by
    rw [Nat.cast_sub hk, Nat.cast_one]
  have hnat : ((k - 1 : ℕ) : ℤ) % (minRepeatPeriod b n : ℤ) =
      (((k - 1) % minRepeatPeriod b n : ℕ) : ℤ) :=
    (Int.natCast_emod (k - 1) (minRepeatPeriod b n)).symm
  rw [hk_sub, hnat, Int.natAbs_natCast]
  have hdecomp : k = ((k - 1) % minRepeatPeriod b n + 1) +
      minRepeatPeriod b n * ((k - 1) / minRepeatPeriod b n) := by
    have hdiv := Nat.mod_add_div (k - 1) (minRepeatPeriod b n)
    omega
  conv_rhs => rw [hdecomp]
  exact (repeatIndicator_add_mul_period (by omega)
    (fun m hm ↦ minRepeatPeriod_spec hb hdvd hne hm) ((k - 1) / minRepeatPeriod b n)).symm

private lemma periodic_add_mul_natCast {g : ℤ → ℤ} {p : ℕ}
    (hg : ∀ k : ℤ, g (k + (p : ℤ)) = g k) (k : ℤ) :
    ∀ q : ℕ, g (k + (p : ℤ) * (q : ℤ)) = g k
  | 0 => by simp
  | q + 1 => by
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, ← add_assoc, hg,
      periodic_add_mul_natCast hg k q]

/-- Uniqueness of the periodic extension $I^n_b : \mathbb{Z} \to \mathbb{Z}$: any periodic
function `g : ℤ → ℤ` with positive period `p ≥ 1` agreeing with `repeatIndicator b n` on
all `m ≥ 1` coincides everywhere with `assocPeriodicFn b n`. -/
theorem assocPeriodicFn_unique {b n p : ℕ} (hb : 2 ≤ b) (hdvd : ¬ b ∣ n)
    (hne : n ≠ digitReverse b n) (hp : 1 ≤ p) {g : ℤ → ℤ}
    (hg_per : ∀ k : ℤ, g (k + (p : ℤ)) = g k)
    (hg_nat : ∀ m : ℕ, 1 ≤ m → g (m : ℤ) = repeatIndicator b n m) :
    ∀ k : ℤ, g k = assocPeriodicFn b n k := by
  intro k
  have hω_pos : 1 ≤ minRepeatPeriod b n := minRepeatPeriod_pos hb hdvd hne
  set ω := minRepeatPeriod b n
  set N : ℕ := (p * ω) * (k.natAbs + 1)
  have hN_ge : k.natAbs + 1 ≤ N := Nat.le_mul_of_pos_left _ (Nat.mul_pos hp hω_pos)
  have hk_neg : -(k.natAbs : ℤ) ≤ k := by
    rcases Int.eq_nat_or_neg k with ⟨m, rfl | rfl⟩ <;> simp
  have hpos_z : (1 : ℤ) ≤ k + (N : ℤ) := by
    have hN_z : (k.natAbs : ℤ) + 1 ≤ (N : ℤ) := by
      have hle := Int.ofNat_le.mpr hN_ge
      rwa [Nat.cast_add, Nat.cast_one] at hle
    linarith
  set M : ℕ := (k + (N : ℤ)).toNat
  have hM_z : (M : ℤ) = k + (N : ℤ) := Int.toNat_of_nonneg (by linarith)
  have hM_ge : 1 ≤ M := by
    have : (1 : ℤ) ≤ (M : ℤ) := hM_z.symm ▸ hpos_z
    exact Int.ofNat_le.mp this
  have hshift_g : g (M : ℤ) = g k := by
    have hN_eq : (N : ℤ) = (p : ℤ) * ((ω * (k.natAbs + 1) : ℕ) : ℤ) := by
      simp only [N, Nat.cast_mul, mul_assoc]
    rw [hM_z, hN_eq, periodic_add_mul_natCast hg_per k (ω * (k.natAbs + 1))]
  have hshift_f : assocPeriodicFn b n (M : ℤ) = assocPeriodicFn b n k := by
    have hN_eq : (N : ℤ) = (ω : ℤ) * ((p * (k.natAbs + 1) : ℕ) : ℤ) := by
      simp only [N, Nat.cast_mul]
      ring
    rw [hM_z, hN_eq, periodic_add_mul_natCast (assocPeriodicFn_add_period b n) k
      (p * (k.natAbs + 1))]
  rw [← hshift_g, ← hshift_f, hg_nat M hM_ge, assocPeriodicFn_natCast hb hdvd hne hM_ge]

/-! ### Divisor-Indicator Expansion and Formulas for $\omega_0(n)_b$ and $c(n)_b$ -/

private lemma indicator_gcd_eq_sum_moebius {D d : ℕ} (hD : 0 < D) (hd : d ∈ D.divisors) (k : ℤ) :
    (if Nat.gcd k.natAbs D = d then (1 : ℤ) else 0) =
      ∑ e ∈ (D / d).divisors, (ArithmeticFunction.moebius e : ℤ) * divIndicator (d * e) k := by
  obtain ⟨hdD, _⟩ := Nat.mem_divisors.mp hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have hDd_pos : 0 < D / d := Nat.div_pos (Nat.le_of_dvd hD hdD) hd_pos
  set q := Nat.gcd k.natAbs D
  have hq_pos : 0 < q := Nat.gcd_pos_of_pos_right k.natAbs hD
  have hqD : q ∣ D := Nat.gcd_dvd_right k.natAbs D
  by_cases hdq : d ∣ q
  · obtain ⟨m, hm⟩ := hdq
    have hm_pos : 0 < m := by
      rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · simp at hm; omega
      · exact hm_pos
    have hm_dvd : m ∣ D / d := by
      rw [← Nat.mul_dvd_mul_iff_left hd_pos, ← hm, Nat.mul_div_cancel' hdD]
      exact hqD
    have hfilt : (D / d).divisors.filter (fun e ↦ e ∣ m) = m.divisors := by
      ext e
      simp only [Finset.mem_filter, Nat.mem_divisors]
      exact ⟨fun h ↦ ⟨h.2, hm_pos.ne'⟩, fun h ↦ ⟨⟨h.1.trans hm_dvd, hDd_pos.ne'⟩, h.1⟩⟩
    have hsum :
        ∑ e ∈ (D / d).divisors, (ArithmeticFunction.moebius e : ℤ) * divIndicator (d * e) k =
          ∑ e ∈ m.divisors, (ArithmeticFunction.moebius e : ℤ) := by
      rw [← hfilt, Finset.sum_filter]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have heD : d * e ∣ D := by
        have heDd : e ∣ D / d := Nat.dvd_of_mem_divisors he
        calc
          d * e ∣ d * (D / d) := Nat.mul_dvd_mul_left d heDd
          _ = D := Nat.mul_div_cancel' hdD
      rw [divIndicator_eq_gcd_of_dvd heD k, divIndicator_def]
      by_cases hem : e ∣ m
      · have hdeq : ((d * e : ℕ) : ℤ) ∣ (q : ℤ) :=
          Int.natCast_dvd_natCast.mpr (hm ▸ Nat.mul_dvd_mul_left d hem)
        rw [ite_eq_left hdeq, ite_eq_left hem, mul_one]
      · have hdeq : ¬ ((d * e : ℕ) : ℤ) ∣ (q : ℤ) := by
          rw [Int.natCast_dvd_natCast, hm, Nat.mul_dvd_mul_iff_left hd_pos]
          exact hem
        rw [ite_eq_right hdeq, ite_eq_right hem, mul_zero]
    rw [hsum, ← ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.moebius_mul_coe_zeta,
      ArithmeticFunction.one_apply]
    have hqm : q = d ↔ m = 1 := by
      rw [hm]
      exact ⟨fun h ↦ Nat.eq_of_mul_eq_mul_left hd_pos (h.trans (mul_one d).symm),
        fun h ↦ by rw [h, mul_one]⟩
    by_cases hm1 : m = 1
    · rw [ite_eq_left (hqm.mpr hm1), ite_eq_left hm1]
    · rw [ite_eq_right (mt hqm.mp hm1), ite_eq_right hm1]
  · have hqd_ne : q ≠ d := fun h ↦ hdq (h ▸ dvd_rfl)
    rw [ite_eq_right hqd_ne]
    symm
    refine Finset.sum_eq_zero fun e he ↦ ?_
    have heD : d * e ∣ D := by
      calc
        d * e ∣ d * (D / d) := Nat.mul_dvd_mul_left d (Nat.dvd_of_mem_divisors he)
        _ = D := Nat.mul_div_cancel' hdD
    rw [divIndicator_eq_gcd_of_dvd heD k, divIndicator_def]
    have hndvd : ¬ ((d * e : ℕ) : ℤ) ∣ (q : ℤ) := by
      rw [Int.natCast_dvd_natCast]
      exact fun h ↦ hdq ((dvd_mul_right d e).trans h)
    rw [ite_eq_right hndvd, mul_zero]

/-- $I^n_b$ can be expressed as a finite $\mathbb{Z}$-linear combination
$\sum_{i=1}^u \lambda_i I_{a_i}$ with $1 \le a_1 < \cdots < a_u$ and $\lambda_i \ne 0$. -/
theorem assocPeriodicFn_eq_sum_divIndicator {b n : ℕ} (hb : 2 ≤ b)
    (hdvd : ¬ b ∣ n) (hne : n ≠ digitReverse b n) :
    ∃ (u : ℕ) (a : Fin u → ℕ) (lam : Fin u → ℤ),
      StrictMono a ∧ (∀ i, 1 ≤ a i) ∧ (∀ i, lam i ≠ 0) ∧
      ∀ k : ℤ, assocPeriodicFn b n k = ∑ i : Fin u, lam i * divIndicator (a i) k := by
  obtain ⟨D, μ, hD_pos, hD_eq⟩ := exists_dvd_sum_divIndicator_eq_sub hb hdvd
  let Δ : ℤ → ℤ := fun k ↦ ∑ d ∈ D.divisors, μ d * divIndicator d k
  let g : ℤ → ℤ := fun k ↦ if Δ k = 0 then 1 else 0
  have hg_per : ∀ k : ℤ, g (k + (D : ℤ)) = g k := by
    intro k
    have hΔ : Δ (k + (D : ℤ)) = Δ k := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdD : d ∣ D := Nat.dvd_of_mem_divisors hd
      have hsh : k + (D : ℤ) = k + (d : ℤ) * ((D / d : ℕ) : ℤ) := by
        have hmul : (D : ℤ) = (d : ℤ) * ((D / d : ℕ) : ℤ) := by
          rw [← Nat.cast_mul, Nat.mul_div_cancel' hdD]
        rw [hmul]
      rw [hsh, divIndicator_add_mul]
    simp only [g, hΔ]
  have hg_nat : ∀ m : ℕ, 1 ≤ m → g (m : ℤ) = repeatIndicator b n m := by
    intro m hm
    have hsub : (factorizationSum (repeatConcat b n m) : ℤ) -
        (factorizationSum (digitReverse b (repeatConcat b n m)) : ℤ) = Δ (m : ℤ) := hD_eq m hm
    have hiff : Δ (m : ℤ) = 0 ↔ repeatConcat b n m ∈ vPalindromes b := by
      rw [mem_vPalindromes_iff, isVPalindrome_iff]
      refine ⟨fun h0 ↦ ⟨hb, not_dvd_repeatConcat hdvd hm,
        repeatConcat_ne_digitReverse hb hdvd hne hm, ?_⟩, fun h ↦ ?_⟩
      · have hsub0 : (factorizationSum (repeatConcat b n m) : ℤ) -
            (factorizationSum (digitReverse b (repeatConcat b n m)) : ℤ) = 0 := hsub.trans h0
        omega
      · rw [← hsub, h.2.2.2, sub_self]
    dsimp only [g]
    rw [repeatIndicator_def]
    by_cases h0 : Δ (m : ℤ) = 0
    · rw [ite_eq_left h0, ite_eq_left (hiff.mp h0)]
    · rw [ite_eq_right h0, ite_eq_right (mt hiff.mpr h0)]
  have hf_eq_g : ∀ k : ℤ, assocPeriodicFn b n k = g k :=
    fun k ↦ (assocPeriodicFn_unique hb hdvd hne hD_pos hg_per hg_nat k).symm
  have hg_gcd : ∀ k : ℤ, g k = g ((Nat.gcd k.natAbs D : ℕ) : ℤ) := by
    intro k
    have hΔ : Δ k = Δ ((Nat.gcd k.natAbs D : ℕ) : ℤ) :=
      Finset.sum_congr rfl fun d hd ↦ by
        rw [divIndicator_eq_gcd_of_dvd (Nat.dvd_of_mem_divisors hd) k]
    simp only [g, hΔ]
  let coeff : ℕ → ℤ := fun m ↦
    ∑ d ∈ D.divisors, ∑ e ∈ (D / d).divisors,
      if m = d * e then g (d : ℤ) * (ArithmeticFunction.moebius e : ℤ) else 0
  have hg_comb : ∀ k : ℤ, g k = ∑ m ∈ D.divisors, coeff m * divIndicator m k := by
    intro k
    have hq_mem : Nat.gcd k.natAbs D ∈ D.divisors :=
      Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right k.natAbs D, by omega⟩
    have hsum_ite :
        g ((Nat.gcd k.natAbs D : ℕ) : ℤ) =
          ∑ d ∈ D.divisors, (if Nat.gcd k.natAbs D = d then g (d : ℤ) else 0) := by
      rw [Finset.sum_ite_eq D.divisors (Nat.gcd k.natAbs D) (fun d ↦ g (d : ℤ)),
        ite_eq_left hq_mem]
    rw [hg_gcd k, hsum_ite]
    have hstep1 :
        ∑ d ∈ D.divisors, (if Nat.gcd k.natAbs D = d then g (d : ℤ) else 0) =
          ∑ d ∈ D.divisors, ∑ e ∈ (D / d).divisors,
            (g (d : ℤ) * (ArithmeticFunction.moebius e : ℤ)) * divIndicator (d * e) k := by
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hite : (if Nat.gcd k.natAbs D = d then g (d : ℤ) else 0) =
          (if Nat.gcd k.natAbs D = d then (1 : ℤ) else 0) * g (d : ℤ) := by
        split_ifs <;> ring
      rw [hite, indicator_gcd_eq_sum_moebius (by omega) hd k, Finset.sum_mul]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      ring
    rw [hstep1]
    have hstep2 :
        ∑ d ∈ D.divisors, ∑ e ∈ (D / d).divisors,
            (g (d : ℤ) * (ArithmeticFunction.moebius e : ℤ)) * divIndicator (d * e) k =
          ∑ d ∈ D.divisors, ∑ e ∈ (D / d).divisors, ∑ m ∈ D.divisors,
            (if m = d * e then g (d : ℤ) * (ArithmeticFunction.moebius e : ℤ) else 0) *
              divIndicator m k := by
      refine Finset.sum_congr rfl fun d hd ↦ Finset.sum_congr rfl fun e he ↦ ?_
      have hde_mem : d * e ∈ D.divisors := by
        refine Nat.mem_divisors.mpr ⟨?_, by omega⟩
        calc
          d * e ∣ d * (D / d) := Nat.mul_dvd_mul_left d (Nat.dvd_of_mem_divisors he)
          _ = D := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd)
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', hde_mem, ↓reduceIte]
    have hswap1 :
        ∑ d ∈ D.divisors, ∑ e ∈ (D / d).divisors, ∑ m ∈ D.divisors,
            (if m = d * e then g (d : ℤ) * (ArithmeticFunction.moebius e : ℤ) else 0) *
              divIndicator m k =
          ∑ d ∈ D.divisors, ∑ m ∈ D.divisors, ∑ e ∈ (D / d).divisors,
            (if m = d * e then g (d : ℤ) * (ArithmeticFunction.moebius e : ℤ) else 0) *
              divIndicator m k :=
      Finset.sum_congr rfl fun d _ ↦ Finset.sum_comm
    rw [hstep2, hswap1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [coeff, Finset.sum_mul]
  let S : Finset ℕ := D.divisors.filter (fun m ↦ coeff m ≠ 0)
  let emb : Fin S.card ↪o ℕ := S.orderEmbOfFin rfl
  refine ⟨S.card, emb, fun i ↦ coeff (emb i), emb.strictMono, ?_, ?_, fun k ↦ ?_⟩
  · intro i
    have hi_mem : emb i ∈ D.divisors := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl i)).1
    exact Nat.pos_of_mem_divisors hi_mem
  · intro i
    exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl i)).2
  · rw [hf_eq_g k, hg_comb k]
    have hfilt : ∑ m ∈ D.divisors, coeff m * divIndicator m k =
        ∑ m ∈ S, coeff m * divIndicator m k := by
      refine (Finset.sum_subset (Finset.filter_subset _ _) fun m hmD hmS ↦ ?_).symm
      have hcm : coeff m = 0 := by
        simp only [Finset.mem_filter, hmD, true_and, not_not] at hmS
        exact hmS
      rw [hcm, zero_mul]
    rw [hfilt]
    conv_lhs => rw [← Finset.image_orderEmbOfFin_univ S rfl]
    exact Finset.sum_image emb.injective.injOn

private lemma geom_sum_divIndicator_root {M d a₀ : ℕ} {ζ : ℂ} (hM : 0 < M)
    (hζ : IsPrimitiveRoot ζ M) (hd_pos : 0 < d) (hdM : d ∣ M) (ha₀_pos : 0 < a₀) (ha₀M : a₀ ∣ M) :
    ∑ k ∈ Finset.range M, (divIndicator d (k : ℤ) : ℂ) * ζ ^ ((M / a₀) * k) =
      if a₀ ∣ d then ((M / d : ℕ) : ℂ) else 0 := by
  set t := M / a₀
  set q := M / d
  have ht_pos : 0 < t := Nat.div_pos (Nat.le_of_dvd hM ha₀M) ha₀_pos
  have hM_eq_t : t * a₀ = M := Nat.div_mul_cancel ha₀M
  have hM_eq_d : d * q = M := Nat.mul_div_cancel' hdM
  have hfilter :
      ∑ k ∈ Finset.range M, (divIndicator d (k : ℤ) : ℂ) * ζ ^ (t * k) =
        ∑ k ∈ (Finset.range M).filter (fun k ↦ d ∣ k), ζ ^ (t * k) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [divIndicator_def]
    by_cases hdk : d ∣ k
    · have hdk_z : (d : ℤ) ∣ (k : ℤ) := Int.natCast_dvd_natCast.mpr hdk
      simp [hdk, hdk_z]
    · have hdk_z : ¬ (d : ℤ) ∣ (k : ℤ) := mt Int.natCast_dvd_natCast.mp hdk
      simp [hdk, hdk_z]
  have himg_eq :
      (Finset.range M).filter (fun k ↦ d ∣ k) = (Finset.range q).image (fun j ↦ d * j) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hkM, ⟨j, rfl⟩⟩
      refine ⟨j, ?_, rfl⟩
      rw [← hM_eq_d] at hkM
      exact Nat.lt_of_mul_lt_mul_left hkM
    · rintro ⟨j, hjq, rfl⟩
      refine ⟨?_, dvd_mul_right d j⟩
      rw [← hM_eq_d]
      exact Nat.mul_lt_mul_of_pos_left hjq hd_pos
  have hinj : Set.InjOn (fun j ↦ d * j) (Finset.range q) :=
    fun j₁ _ j₂ _ h ↦ Nat.eq_of_mul_eq_mul_left hd_pos h
  rw [hfilter, himg_eq, Finset.sum_image hinj]
  have hpow_rw : ∑ j ∈ Finset.range q, ζ ^ (t * (d * j)) =
      ∑ j ∈ Finset.range q, (ζ ^ (t * d)) ^ j := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← pow_mul, mul_assoc]
  rw [hpow_rw]
  have hx_pow : (ζ ^ (t * d)) ^ q = 1 := by
    rw [← pow_mul, mul_assoc, hM_eq_d, mul_comm t M, pow_mul, hζ.pow_eq_one, one_pow]
  have hx_eq_one_iff : ζ ^ (t * d) = 1 ↔ a₀ ∣ d := by
    rw [hζ.pow_eq_one_iff_dvd (t * d), ← hM_eq_t, Nat.mul_dvd_mul_iff_left ht_pos]
  by_cases ha₀d : a₀ ∣ d
  · rw [ite_eq_left ha₀d, hx_eq_one_iff.mpr ha₀d]
    simp [q]
  · rw [ite_eq_right ha₀d]
    have hx_ne : ζ ^ (t * d) ≠ 1 := mt hx_eq_one_iff.mp ha₀d
    have hmul : (ζ ^ (t * d) - 1) * ∑ j ∈ Finset.range q, (ζ ^ (t * d)) ^ j = 0 := by
      rw [mul_geom_sum, hx_pow, sub_self]
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hx_ne)

private lemma sum_assocPeriodicFn_root_eq_zero {b n M t : ℕ} {ζ : ℂ} (hM : 0 < M)
    (hωM : minRepeatPeriod b n ∣ M) (hζ : IsPrimitiveRoot ζ M)
    (ht_dvd : ¬ (M ∣ t * minRepeatPeriod b n)) :
    ∑ k ∈ Finset.range M, (assocPeriodicFn b n (k : ℤ) : ℂ) * ζ ^ (t * k) = 0 := by
  have hM_nz : NeZero M := ⟨hM.ne'⟩
  set ω := minRepeatPeriod b n
  set S : ℂ := ∑ k ∈ Finset.range M, (assocPeriodicFn b n (k : ℤ) : ℂ) * ζ ^ (t * k)
  have hf_per_M : ∀ k : ℕ, assocPeriodicFn b n (((k + ω) % M : ℕ) : ℤ) =
      assocPeriodicFn b n (k : ℤ) := by
    intro k
    obtain ⟨q, hq⟩ := hωM
    have hdiv := Nat.mod_add_div (k + ω) M
    have hcast : ((k + ω : ℕ) : ℤ) =
        (((k + ω) % M : ℕ) : ℤ) + (ω : ℤ) * ((q * ((k + ω) / M) : ℕ) : ℤ) := by
      have hnat : k + ω = (k + ω) % M + ω * (q * ((k + ω) / M)) := by
        rw [← mul_assoc, ← hq, hdiv]
      exact_mod_cast hnat
    have h1 := periodic_add_mul_natCast (assocPeriodicFn_add_period b n)
      (((k + ω) % M : ℕ) : ℤ) (q * ((k + ω) / M))
    rw [← hcast] at h1
    rw [← h1]
    have hkw : ((k + ω : ℕ) : ℤ) = (k : ℤ) + (ω : ℤ) := Nat.cast_add k ω
    rw [hkw, assocPeriodicFn_add_period b n]
  have hζ_shift : ∀ k : ℕ, ζ ^ (t * ((k + ω) % M)) = ζ ^ (t * k) * ζ ^ (t * ω) := by
    intro k
    have hdiv := Nat.mod_add_div (k + ω) M
    calc
      ζ ^ (t * ((k + ω) % M))
          = ζ ^ (t * ((k + ω) % M)) * (ζ ^ M) ^ (t * ((k + ω) / M)) := by
            rw [hζ.pow_eq_one, one_pow, mul_one]
      _ = ζ ^ (t * ((k + ω) % M + M * ((k + ω) / M))) := by
            rw [← pow_mul, ← pow_add, mul_add, mul_left_comm]
      _ = ζ ^ (t * (k + ω)) := by rw [hdiv]
      _ = ζ ^ (t * k) * ζ ^ (t * ω) := by rw [mul_add, pow_add]
  have hbij : S = ∑ k ∈ Finset.range M,
      (assocPeriodicFn b n (((k + ω) % M : ℕ) : ℤ) : ℂ) * ζ ^ (t * ((k + ω) % M)) := by
    symm
    refine Finset.sum_nbij' (fun k ↦ (k + ω) % M) (fun j ↦ ((j : ZMod M) - (ω : ZMod M)).val)
      (fun k _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hM))
      (fun j _ ↦ Finset.mem_range.mpr (ZMod.val_lt _)) ?_ ?_ (fun _ _ ↦ rfl)
    · intro k hk
      have hk_lt : k < M := Finset.mem_range.mp hk
      have hcast_mod : (((k + ω) % M : ℕ) : ZMod M) = (k : ZMod M) + (ω : ZMod M) := by
        rw [ZMod.natCast_mod, Nat.cast_add]
      rw [hcast_mod, add_sub_cancel_right, ZMod.val_natCast_of_lt hk_lt]
    · intro j hj
      have hj_lt : j < M := Finset.mem_range.mp hj
      have hval : (((((j : ZMod M) - (ω : ZMod M)).val + ω : ℕ) : ZMod M)) = (j : ZMod M) := by
        rw [Nat.cast_add, ZMod.natCast_zmod_val, sub_add_cancel]
      have hmod : (((j : ZMod M) - (ω : ZMod M)).val + ω) % M =
          (((((j : ZMod M) - (ω : ZMod M)).val + ω : ℕ) : ZMod M)).val := by
        rw [ZMod.val_natCast]
      rw [hmod, hval, ZMod.val_natCast_of_lt hj_lt]
  have hS_mul : S = S * ζ ^ (t * ω) := by
    calc
      S = ∑ k ∈ Finset.range M,
            (assocPeriodicFn b n (((k + ω) % M : ℕ) : ℤ) : ℂ) * ζ ^ (t * ((k + ω) % M)) := hbij
      _ = ∑ k ∈ Finset.range M,
            ((assocPeriodicFn b n (k : ℤ) : ℂ) * ζ ^ (t * k)) * ζ ^ (t * ω) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [hf_per_M k, hζ_shift k, mul_assoc]
      _ = S * ζ ^ (t * ω) := (Finset.sum_mul _ _ _).symm
  have hsub_zero : S * (ζ ^ (t * ω) - 1) = 0 := by
    rw [mul_sub, mul_one, ← hS_mul, sub_self]
  have hζ_ne : ζ ^ (t * ω) ≠ 1 := mt (hζ.pow_eq_one_iff_dvd (t * ω)).mp ht_dvd
  exact (mul_eq_zero.mp hsub_zero).resolve_right (sub_ne_zero.mpr hζ_ne)

/-- Formula $\omega_0(n)_b = \mathrm{lcm}\{a_1, \ldots, a_u\}$ for the minimal positive period
from a reduced divisor-indicator expansion of $I^n_b$. -/
theorem minRepeatPeriod_eq_lcm {b n u : ℕ}
    (hb : 2 ≤ b) (hdvd : ¬ b ∣ n) (hne : n ≠ digitReverse b n)
    {a : Fin u → ℕ} {lam : Fin u → ℤ}
    (ha_mono : StrictMono a) (ha_pos : ∀ i, 1 ≤ a i) (hlam : ∀ i, lam i ≠ 0)
    (hexpr : ∀ k : ℤ, assocPeriodicFn b n k = ∑ i : Fin u, lam i * divIndicator (a i) k) :
    minRepeatPeriod b n = (Finset.univ.image a).lcm id := by
  set L : ℕ := (Finset.univ.image a).lcm id
  set ω : ℕ := minRepeatPeriod b n
  have hL_pos : 0 < L := by
    rw [Nat.pos_iff_ne_zero, Finset.lcm_ne_zero_iff]
    rintro x hx
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.ne_of_gt (ha_pos i)
  have hω_pos : 0 < ω := minRepeatPeriod_pos hb hdvd hne
  have hω_le_L : ω ≤ L := by
    refine minRepeatPeriod_le_of_period hL_pos fun k hk ↦ ?_
    have hkL : 1 ≤ k + L := by omega
    have h_ind_eq : repeatIndicator b n (k + L) = repeatIndicator b n k := by
      rw [← assocPeriodicFn_natCast hb hdvd hne hk, ← assocPeriodicFn_natCast hb hdvd hne hkL,
        hexpr, hexpr]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hai_L : a i ∣ L := Finset.dvd_lcm (Finset.mem_image_of_mem a (Finset.mem_univ i))
      have hsh : ((k + L : ℕ) : ℤ) = (k : ℤ) + (a i : ℤ) * ((L / a i : ℕ) : ℤ) := by
        rw [Nat.cast_add, ← Nat.cast_mul, Nat.mul_div_cancel' hai_L]
      rw [hsh, divIndicator_add_mul]
    rw [repeatIndicator_def, repeatIndicator_def] at h_ind_eq
    by_cases h1 : repeatConcat b n (k + L) ∈ vPalindromes b <;>
      by_cases h2 : repeatConcat b n k ∈ vPalindromes b
    · exact iff_of_true h2 h1
    · rw [ite_eq_left h1, ite_eq_right h2] at h_ind_eq
      omega
    · rw [ite_eq_right h1, ite_eq_left h2] at h_ind_eq
      omega
    · exact iff_of_false h2 h1
  have hL_dvd_ω : L ∣ ω := by
    by_contra hnot_dvd
    rw [Finset.lcm_dvd_iff] at hnot_dvd
    push Not at hnot_dvd
    obtain ⟨x, hx, hx_not_dvd⟩ := hnot_dvd
    obtain ⟨i₀, -, rfl⟩ := Finset.mem_image.mp hx
    let bad : Finset (Fin u) := Finset.univ.filter (fun i ↦ ¬ (a i ∣ ω))
    have hbad_ne : bad.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hx_not_dvd⟩⟩
    set m : Fin u := bad.max' hbad_ne
    have hm_not_dvd : ¬ (a m ∣ ω) := (Finset.mem_filter.mp (Finset.max'_mem bad hbad_ne)).2
    have ham_dvd_iff : ∀ i : Fin u, a m ∣ a i ↔ i = m := by
      intro i
      refine ⟨fun hd ↦ ?_, fun h ↦ h ▸ dvd_rfl⟩
      rcases lt_trichotomy i m with hlt | rfl | hgt
      · exact absurd (Nat.le_of_dvd (ha_pos i) hd) (not_le.mpr (ha_mono hlt))
      · rfl
      · have hi_not_bad : i ∉ bad :=
          fun hi_mem ↦ not_le_of_gt hgt (Finset.le_max' bad i hi_mem)
        have hai_ω : a i ∣ ω := by
          simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi_not_bad
          exact hi_not_bad
        exact absurd (hd.trans hai_ω) hm_not_dvd
    set M : ℕ := Nat.lcm L ω
    have hM_pos : 0 < M := Nat.lcm_pos hL_pos hω_pos
    have ham_L : a m ∣ L := Finset.dvd_lcm (Finset.mem_image_of_mem a (Finset.mem_univ m))
    have ham_M : a m ∣ M := ham_L.trans (Nat.dvd_lcm_left L ω)
    have hω_M : ω ∣ M := Nat.dvd_lcm_right L ω
    set t : ℕ := M / a m
    have ht_pos : 0 < t := Nat.div_pos (Nat.le_of_dvd hM_pos ham_M) (ha_pos m)
    have ht_not_dvd : ¬ (M ∣ t * ω) := by
      intro hd
      have hM_eq : t * a m = M := Nat.div_mul_cancel ham_M
      rw [← hM_eq, Nat.mul_dvd_mul_iff_left ht_pos] at hd
      exact hm_not_dvd hd
    set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / M)
    have hζ : IsPrimitiveRoot ζ M := Complex.isPrimitiveRoot_exp M hM_pos.ne'
    have hS_zero :
        ∑ k ∈ Finset.range M, (assocPeriodicFn b n (k : ℤ) : ℂ) * ζ ^ (t * k) = 0 :=
      sum_assocPeriodicFn_root_eq_zero hM_pos hω_M hζ ht_not_dvd
    have hS_eval :
        ∑ k ∈ Finset.range M, (assocPeriodicFn b n (k : ℤ) : ℂ) * ζ ^ (t * k) =
          (lam m : ℂ) * (t : ℂ) := by
      have hsum1 :
          ∑ k ∈ Finset.range M, (assocPeriodicFn b n (k : ℤ) : ℂ) * ζ ^ (t * k) =
            ∑ i : Fin u, (lam i : ℂ) *
              ∑ k ∈ Finset.range M, (divIndicator (a i) (k : ℤ) : ℂ) * ζ ^ (t * k) := by
        simp_rw [hexpr, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
      rw [hsum1]
      refine (Finset.sum_eq_single m (fun i _ hi ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ m) h)).trans ?_
      · have hai_M : a i ∣ M :=
          (Finset.dvd_lcm (Finset.mem_image_of_mem a (Finset.mem_univ i))).trans
            (Nat.dvd_lcm_left L ω)
        rw [geom_sum_divIndicator_root hM_pos hζ (ha_pos i) hai_M (ha_pos m) ham_M,
          ite_eq_right (mt (ham_dvd_iff i).mp hi), mul_zero]
      · rw [geom_sum_divIndicator_root hM_pos hζ (ha_pos m) ham_M (ha_pos m) ham_M,
          ite_eq_left dvd_rfl]
    rw [hS_eval] at hS_zero
    rcases mul_eq_zero.mp hS_zero with hlam_z | ht_z
    · exact hlam m (Int.cast_eq_zero.mp hlam_z)
    · exact ht_pos.ne' (Nat.cast_eq_zero.mp ht_z)
  exact Nat.le_antisymm hω_le_L (Nat.le_of_dvd hω_pos hL_dvd_ω)

/-- Formula $c(n)_b = a_1$ (or $\infty$ if $u = 0$) for the minimal repeat count from a reduced
divisor-indicator expansion of $I^n_b$. -/
theorem minRepeatConcat_eq_ite {b n u : ℕ}
    (hb : 2 ≤ b) (hdvd : ¬ b ∣ n) (hne : n ≠ digitReverse b n)
    {a : Fin u → ℕ} {lam : Fin u → ℤ}
    (ha_mono : StrictMono a) (ha_pos : ∀ i, 1 ≤ a i) (hlam : ∀ i, lam i ≠ 0)
    (hexpr : ∀ k : ℤ, assocPeriodicFn b n k = ∑ i : Fin u, lam i * divIndicator (a i) k) :
    minRepeatConcat b n = if h : 0 < u then (a ⟨0, h⟩ : WithTop ℕ) else ⊤ := by
  split_ifs with hu
  · let i₀ : Fin u := ⟨0, hu⟩
    have hlt_not_mem : ∀ k : ℕ, 1 ≤ k → k < a i₀ → repeatConcat b n k ∉ vPalindromes b := by
      intro k hk hlt
      have hind_zero : repeatIndicator b n k = 0 := by
        rw [← assocPeriodicFn_natCast hb hdvd hne hk, hexpr]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hai_ge : a i₀ ≤ a i := ha_mono.monotone (Nat.zero_le i.1)
        have hndvd : ¬ ((a i : ℤ) ∣ (k : ℤ)) := by
          rw [Int.natCast_dvd_natCast]
          exact Nat.not_dvd_of_pos_of_lt (by omega) (lt_of_lt_of_le hlt hai_ge)
        rw [divIndicator_of_not_dvd hndvd, mul_zero]
      rw [repeatIndicator_def] at hind_zero
      by_contra hmem
      rw [ite_eq_left hmem] at hind_zero
      omega
    have ha₀_val : assocPeriodicFn b n (a i₀ : ℤ) = lam i₀ := by
      rw [hexpr]
      refine (Finset.sum_eq_single i₀ (fun i _ hi ↦ ?_)
        (fun h ↦ absurd (Finset.mem_univ i₀) h)).trans ?_
      · have hilt : i₀ < i := Nat.pos_of_ne_zero fun h0 ↦ hi (Fin.ext h0)
        have hndvd : ¬ ((a i : ℤ) ∣ (a i₀ : ℤ)) := by
          rw [Int.natCast_dvd_natCast]
          exact Nat.not_dvd_of_pos_of_lt (ha_pos i₀) (ha_mono hilt)
        rw [divIndicator_of_not_dvd hndvd, mul_zero]
      · rw [divIndicator_of_dvd dvd_rfl, mul_one]
    have hlam₀_one : lam i₀ = 1 := by
      have heq : repeatIndicator b n (a i₀) = lam i₀ :=
        (assocPeriodicFn_natCast hb hdvd hne (ha_pos i₀)).symm.trans ha₀_val
      rw [repeatIndicator_def] at heq
      by_cases hmem : repeatConcat b n (a i₀) ∈ vPalindromes b
      · rw [ite_eq_left hmem] at heq
        exact heq.symm
      · rw [ite_eq_right hmem] at heq
        exact absurd heq.symm (hlam i₀)
    have ha₀_mem : repeatConcat b n (a i₀) ∈ vPalindromes b := by
      have heq : repeatIndicator b n (a i₀) = 1 :=
        (assocPeriodicFn_natCast hb hdvd hne (ha_pos i₀)).symm.trans (ha₀_val.trans hlam₀_one)
      rw [repeatIndicator_def] at heq
      by_contra hnot
      rw [ite_eq_right hnot] at heq
      omega
    have hex : ∃ k : ℕ, 1 ≤ k ∧ repeatConcat b n k ∈ vPalindromes b := ⟨a i₀, ha_pos i₀, ha₀_mem⟩
    rw [minRepeatConcat_def, dite_eq_left hex]
    congr 1
    refine le_antisymm (@Nat.find_min' _ (Classical.decPred _) hex (a i₀) ⟨ha_pos i₀, ha₀_mem⟩) ?_
    by_contra hlt
    push Not at hlt
    exact hlt_not_mem _ (@Nat.find_spec _ (Classical.decPred _) hex).1 hlt
      (@Nat.find_spec _ (Classical.decPred _) hex).2
  · have hu0 : u = 0 := by omega
    subst hu0
    have hnot_ex : ¬ ∃ k : ℕ, 1 ≤ k ∧ repeatConcat b n k ∈ vPalindromes b := by
      rintro ⟨k, hk, hmem⟩
      have hind : repeatIndicator b n k = 1 := by rw [repeatIndicator_def, ite_eq_left hmem]
      rw [← assocPeriodicFn_natCast hb hdvd hne hk, hexpr] at hind
      simp at hind
    rw [minRepeatConcat_def, dite_eq_right hnot_ex]

/-- Exact formulas $\omega_0(n)_b = \mathrm{lcm}\{a_1, \ldots, a_u\}$ and $c(n)_b = a_1$
(or $\infty$ if $u = 0$) from a reduced divisor-indicator expansion of $I^n_b$. -/
theorem minRepeatPeriod_and_minRepeatConcat_of_sum_divIndicator {b n u : ℕ}
    (hb : 2 ≤ b) (hdvd : ¬ b ∣ n) (hne : n ≠ digitReverse b n)
    {a : Fin u → ℕ} {lam : Fin u → ℤ}
    (ha_mono : StrictMono a) (ha_pos : ∀ i, 1 ≤ a i) (hlam : ∀ i, lam i ≠ 0)
    (hexpr : ∀ k : ℤ, assocPeriodicFn b n k = ∑ i : Fin u, lam i * divIndicator (a i) k) :
    minRepeatPeriod b n = (Finset.univ.image a).lcm id ∧
      minRepeatConcat b n = if h : 0 < u then (a ⟨0, h⟩ : WithTop ℕ) else ⊤ :=
  ⟨minRepeatPeriod_eq_lcm hb hdvd hne ha_mono ha_pos hlam hexpr,
    minRepeatConcat_eq_ite hb hdvd hne ha_mono ha_pos hlam hexpr⟩

/-! ### Infinitude of Base-`b` $v$-Palindromes -/

/-- If `2 ≤ b` and there exists at least one base-`b` $v$-palindrome, then there exist infinitely
many base-`b` $v$-palindromes. -/
theorem infinite_vPalindromes_of_nonempty {b : ℕ} (hb : 2 ≤ b)
    (hne : (vPalindromes b).Nonempty) :
    (vPalindromes b).Infinite := by
  obtain ⟨n, hn⟩ := hne
  have hn_pal : IsVPalindrome b n := mem_vPalindromes_iff.mp hn
  obtain ⟨ω, hω_pos, hω_per⟩ :=
    exists_period_repeatConcat_mem_vPalindromes hb hn_pal.not_dvd hn_pal.ne_digitReverse
  have hf_mem : ∀ m : ℕ, repeatConcat b n (1 + m * ω) ∈ vPalindromes b := by
    intro m
    induction m with
    | zero => simpa only [zero_mul, add_zero, repeatConcat_one_count] using hn
    | succ m ih =>
      rw [show 1 + (m + 1) * ω = (1 + m * ω) + ω by ring]
      exact (hω_per (1 + m * ω) (by omega)).mp ih
  have hf_mono : StrictMono (fun m : ℕ ↦ repeatConcat b n (1 + m * ω)) :=
    (strictMono_repeatConcat hb hn_pal.pos).comp
      (fun m₁ m₂ hlt ↦ Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hlt hω_pos) 1)
  exact Set.infinite_of_injective_forall_mem hf_mono.injective hf_mem

end Papers.arxiv_2405_05267
