module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Sowa, J. Fransson, "Nonlocal coherent
   states in an infinite array of boson sites", arXiv:2412.05991 (v1),
   https://arxiv.org/abs/2412.05991. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2412_05991.FockArithmetic

import Mathlib.NumberTheory.SumPrimeReciprocals

/-!
# Generalized Prime Zeta Functions and Multiplicative Prime-Power Products

This module formalizes the prime-factorial square `pnatFactSq`, multiplicative prime-power
products `pnatPrimeProd` and `pnatRealPrimeProd`, and generalized prime zeta functions
`complexGenPrimeZeta`, `realGenPrimeZeta`, and `weightedGenPrimeZeta` on the shared arithmetic
carriers `primeExp`, `primeOmega`, `primeFactorFinset`, and `factWeight` under standard Lean
axioms (`arXiv:2412.05991v1`, Subsections 2.1, 4.1, and 6.1–6.3).

## Main declarations

- `Papers.arxiv_2412_05991.pnatFactSq`: positive-integer prime-factorial square
  $x_k^2 = \prod_{p \mid k} a_p(k)!$, bridged to `factWeight k ^ 2` via `pnatFactSq_cast_real`
  and `pnatFactSq_cast_complex`.
- `Papers.arxiv_2412_05991.pnatPrimeProd`, `Papers.arxiv_2412_05991.pnatRealPrimeProd`:
  completely multiplicative prime-power products $\prod_{p \mid k} w_p^{a_p(k)}$ over `ℂ` and `ℝ`.
- `Papers.arxiv_2412_05991.complexGenPrimeZeta`, `Papers.arxiv_2412_05991.realGenPrimeZeta`,
  `Papers.arxiv_2412_05991.weightedGenPrimeZeta`: generalized prime zeta functions $P_n(s)$,
  real restrictions $P_n(\sigma)$, and weighted variants $P_n(s, z)$ indexed by $\Omega(k) = n$,
  together with $n = 0, 1, 2$ evaluations and strict inequality
  `realPrimeZeta_two_mul_lt_genPrimeZeta_two`.

## Source correspondence

Corresponds to `arXiv:2412.05991v1`, Subsections 2.1, 4.1, and 6.1–6.3.

## Formalization Notes

- In Subsection 6.3 of `arXiv:2412.05991v1`, the identity stated for
  $P_2(s, \vec{z})$ writes $\frac{1}{2}(P_1(s, \vec{z})^2 + P_1(2s, \vec{z}))$ without squaring
  the weights $z_p$ in the second term. Expanding $(\sum_p p^{-s} z_p)^2 = \sum_p p^{-2s} z_p^2 +
  2\sum_{p < q} (pq)^{-s} z_p z_q$ shows that the diagonal contribution is $P_1(2s, \vec{z}^2)$
  with $(\vec{z}^2)_p = z_p^2$. The repaired identity is proved in `weightedGenPrimeZeta_two`,
  and a concrete counterexample satisfying all standing assumptions ($s = 2$, $z_p = 2$) is
  formalized in `weightedGenPrimeZeta_two_counterexample`.
-/

public section

noncomputable section

open scoped ComplexConjugate ENNReal NNReal Topology
open Filter Finset

/-! ### Real and complex prime zeta functions -/

/-- The real prime zeta function $P(\sigma) = \sum_{p} p^{-\sigma}$. -/
@[expose] def Real.primeZeta (σ : ℝ) : ℝ :=
  ∑' p : Nat.Primes, (p : ℝ) ^ (-σ)

/-- Unfolding lemma for `Real.primeZeta`. -/
theorem Real.primeZeta_def (σ : ℝ) :
    Real.primeZeta σ = ∑' p : Nat.Primes, (p : ℝ) ^ (-σ) := rfl

/-- The complex prime zeta function $P(s) = \sum_{p} p^{-s}$. -/
@[expose] def Complex.primeZeta (s : ℂ) : ℂ :=
  ∑' p : Nat.Primes, (p : ℂ) ^ (-s)

/-- Unfolding lemma for `Complex.primeZeta`. -/
theorem Complex.primeZeta_def (s : ℂ) :
    Complex.primeZeta s = ∑' p : Nat.Primes, (p : ℂ) ^ (-s) := rfl

/-- Summability criterion $\sum_p p^{-\sigma} < \infty \iff 1 < \sigma$. -/
theorem Real.summable_prime_rpow_neg_iff {σ : ℝ} :
    Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-σ)) ↔ 1 < σ := by
  rw [Nat.Primes.summable_rpow]
  constructor <;> intro h <;> linarith

/-- Summability criterion $\sum_p p^{-s}$ converges unconditionally iff $1 < \mathrm{Re}(s)$. -/
theorem Complex.summable_prime_cpow_neg_iff {s : ℂ} :
    Summable (fun p : Nat.Primes ↦ (p : ℂ) ^ (-s)) ↔ 1 < s.re := by
  rw [← summable_norm_iff, ← Real.summable_prime_rpow_neg_iff]
  refine summable_congr fun p ↦ ?_
  have hp : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr p.prop.pos
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hp, Complex.neg_re]

/-- Restriction of `Complex.primeZeta` to real arguments agrees with `Real.primeZeta`. -/
theorem Complex.primeZeta_ofReal (σ : ℝ) :
    Complex.primeZeta σ = (Real.primeZeta σ : ℂ) := by
  rw [Complex.primeZeta_def, Real.primeZeta_def, Complex.ofReal_tsum]
  refine tsum_congr fun p ↦ ?_
  rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, Complex.ofReal_cpow (Nat.cast_nonneg _)]

/-- Real part of `Complex.primeZeta` on real arguments equals `Real.primeZeta`. -/
theorem Real.primeZeta_eq_re_complex (σ : ℝ) :
    Real.primeZeta σ = (Complex.primeZeta σ).re := by
  rw [Complex.primeZeta_ofReal, Complex.ofReal_re]

/-- Expansion of `Complex.primeZeta` as a `ℕ`-indexed sum filtered by `Nat.Prime`. -/
theorem Complex.primeZeta_eq_tsum_ite (s : ℂ) :
    Complex.primeZeta s = ∑' n : ℕ, if n.Prime then (n : ℂ) ^ (-s) else 0 := by
  let e : Nat.Primes ≃ {n : ℕ | n.Prime} :=
    { toFun := fun p ↦ ⟨p.1, p.2⟩, invFun := fun p ↦ ⟨p.1, p.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Complex.primeZeta_def]
  calc ∑' p : Nat.Primes, (p : ℂ) ^ (-s)
      = ∑' x : {n : ℕ | n.Prime}, (x.1 : ℂ) ^ (-s) :=
        e.tsum_eq (fun x : {n : ℕ | n.Prime} ↦ (x.1 : ℂ) ^ (-s))
    _ = ∑' n : ℕ, if n.Prime then (n : ℂ) ^ (-s) else 0 :=
        (_root_.tsum_subtype {n : ℕ | n.Prime} (fun n : ℕ ↦ (n : ℂ) ^ (-s))).trans
          (tsum_congr fun n ↦ by simp [Set.indicator])

/-- Nonnegativity of `Real.primeZeta`. -/
theorem Real.primeZeta_nonneg (σ : ℝ) : 0 ≤ Real.primeZeta σ :=
  tsum_nonneg fun _p ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _

/-- Strict positivity of `Real.primeZeta σ` for $\sigma > 1$. -/
theorem Real.primeZeta_pos {σ : ℝ} (hσ : 1 < σ) : 0 < Real.primeZeta σ :=
  (Real.summable_prime_rpow_neg_iff.mpr hσ).tsum_pos
    (fun _p ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    ⟨2, Nat.prime_two⟩ (by positivity)

/-- `Real.primeZeta` is strictly antitone on $(1, \infty)$. -/
theorem Real.primeZeta_strictAntiOn : StrictAntiOn Real.primeZeta (Set.Ioi 1) := by
  intro σ₁ hσ₁ σ₂ hσ₂ hlt
  have h1 : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-σ₁)) :=
    Real.summable_prime_rpow_neg_iff.mpr hσ₁
  have h2 : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-σ₂)) :=
    Real.summable_prime_rpow_neg_iff.mpr hσ₂
  refine h2.tsum_lt_tsum (i := ⟨2, Nat.prime_two⟩) (fun p ↦ ?_) ?_ h1
  · have hp : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast p.prop.one_lt.le
    exact Real.rpow_le_rpow_of_exponent_le hp (by linarith)
  · exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

/-- Strict upper bound $P(2) < \mathrm{Re}(\zeta(2)) - 1$. -/
theorem Real.primeZeta_two_lt_riemannZeta_two_sub_one :
    Real.primeZeta 2 < (riemannZeta 2).re - 1 := by
  have hζ : (riemannZeta 2).re = ∑' n : ℕ, 1 / (n : ℝ) ^ 2 := by
    rw [show (2 : ℂ) = ((2 : ℕ) : ℂ) by norm_num, zeta_nat_eq_tsum_of_gt_one one_lt_two]
    rw [show (fun n : ℕ ↦ 1 / (n : ℂ) ^ 2) = fun n : ℕ ↦ ((1 / (n : ℝ) ^ 2 : ℝ) : ℂ) by
      ext n; push_cast; rfl, ← Complex.ofReal_tsum, Complex.ofReal_re]
  have hpz : Real.primeZeta 2 = ∑' n : ℕ, if n.Prime then 1 / (n : ℝ) ^ 2 else 0 := by
    let e : Nat.Primes ≃ {n : ℕ | n.Prime} :=
      { toFun := fun p ↦ ⟨p.1, p.2⟩, invFun := fun p ↦ ⟨p.1, p.2⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
    rw [Real.primeZeta_def]
    calc ∑' p : Nat.Primes, (p : ℝ) ^ (-(2 : ℝ))
        = ∑' x : {n : ℕ | n.Prime}, (x.1 : ℝ) ^ (-(2 : ℝ)) :=
          e.tsum_eq (fun x : {n : ℕ | n.Prime} ↦ (x.1 : ℝ) ^ (-(2 : ℝ)))
      _ = ∑' n : ℕ, if n.Prime then 1 / (n : ℝ) ^ 2 else 0 := by
          refine (_root_.tsum_subtype {n : ℕ | n.Prime}
            (fun n : ℕ ↦ (n : ℝ) ^ (-(2 : ℝ)))).trans (tsum_congr fun n ↦ ?_)
          by_cases hn : n.Prime <;>
            simp [Set.indicator, hn, Real.rpow_neg (Nat.cast_nonneg _), one_div]
  have hg : Summable (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  have hp_sum : Summable (fun n : ℕ ↦ if n.Prime then 1 / (n : ℝ) ^ 2 else 0) :=
    hg.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
      (fun n ↦ by split_ifs; exacts [le_rfl, by positivity])
  have h1_sum : Summable (fun n : ℕ ↦ if n = 1 then (1 : ℝ) else 0) :=
    summable_of_ne_finset_zero (s := {1}) fun n hn ↦ by simp [show n ≠ 1 by simpa using hn]
  have h1_eq : (∑' n : ℕ, if n = 1 then (1 : ℝ) else 0) = 1 := by simp
  have hadd : Real.primeZeta 2 + 1 =
      ∑' n : ℕ, if n.Prime ∨ n = 1 then 1 / (n : ℝ) ^ 2 else 0 := by
    calc Real.primeZeta 2 + 1
        = (∑' n : ℕ, if n.Prime then 1 / (n : ℝ) ^ 2 else 0) +
            ∑' n : ℕ, if n = 1 then (1 : ℝ) else 0 := by rw [hpz, h1_eq]
      _ = ∑' n : ℕ, ((if n.Prime then 1 / (n : ℝ) ^ 2 else 0) +
            (if n = 1 then (1 : ℝ) else 0)) := (hp_sum.tsum_add h1_sum).symm
      _ = ∑' n : ℕ, if n.Prime ∨ n = 1 then 1 / (n : ℝ) ^ 2 else 0 := by
            refine tsum_congr fun n ↦ ?_
            by_cases hn1 : n = 1
            · subst hn1; simp [Nat.not_prime_one]
            · by_cases hnp : n.Prime <;> simp [hn1, hnp]
  have hf_sum : Summable (fun n : ℕ ↦ if n.Prime ∨ n = 1 then 1 / (n : ℝ) ^ 2 else 0) :=
    hg.of_nonneg_of_le (fun n ↦ by split_ifs <;> positivity)
      (fun n ↦ by split_ifs; exacts [le_rfl, by positivity])
  have hlt : Real.primeZeta 2 + 1 < (riemannZeta 2).re := by
    rw [hadd, hζ]
    refine hf_sum.tsum_lt_tsum (i := 4)
      (fun n ↦ by split_ifs; exacts [le_rfl, by positivity]) ?_ hg
    norm_num [show ¬ Nat.Prime 4 by decide]
  linarith

namespace Papers.arxiv_2412_05991

/-! ### Prime-factorial squares and multiplicative prime-power products -/

/-- Prime-factorial square $x_k^2 = \prod_{p \mid k} a_p(k)!$ for $k \in \mathbb{N}_+$. -/
def pnatFactSq (k : ℕ+) : ℕ :=
  ∏ p ∈ primeFactorFinset k, (primeExp p k).factorial

theorem pnatFactSq_def (k : ℕ+) :
    pnatFactSq k = ∏ p ∈ primeFactorFinset k, (primeExp p k).factorial := by rfl

/-- Positivity $0 < x_k^2$ for every positive integer $k$. -/
theorem pnatFactSq_pos (k : ℕ+) : 0 < pnatFactSq k := by
  rw [pnatFactSq_def]; exact Finset.prod_pos fun _p _hp ↦ Nat.factorial_pos _

/-- Non-vanishing $x_k^2 \ne 0$ for every positive integer $k$. -/
theorem pnatFactSq_ne_zero (k : ℕ+) : pnatFactSq k ≠ 0 := (pnatFactSq_pos k).ne'

@[simp] theorem pnatFactSq_cast_real (k : ℕ+) : (pnatFactSq k : ℝ) = factWeight k ^ 2 := by
  rw [pnatFactSq_def, factWeight_sq, Nat.cast_prod]

@[simp] theorem pnatFactSq_cast_complex (k : ℕ+) : (pnatFactSq k : ℂ) = (factWeight k : ℂ) ^ 2 := by
  rw [← Complex.ofReal_natCast, pnatFactSq_cast_real, Complex.ofReal_pow]

@[simp, grind =] theorem pnatFactSq_one : pnatFactSq 1 = 1 := by
  apply Nat.cast_injective (R := ℝ)
  rw [pnatFactSq_cast_real, factWeight_one, one_pow, Nat.cast_one]

/-- Multiplicativity of `pnatFactSq` on coprime positive integers. -/
theorem pnatFactSq_mul_of_coprime {m n : ℕ+} (hmn : Nat.Coprime m n) :
    pnatFactSq (m * n) = pnatFactSq m * pnatFactSq n := by
  apply Nat.cast_injective (R := ℝ)
  rw [Nat.cast_mul, pnatFactSq_cast_real, pnatFactSq_cast_real, pnatFactSq_cast_real,
    factWeight_mul_of_coprime hmn, mul_pow]

/-- Evaluation $x_{p^e}^2 = e!$ on prime powers. -/
theorem pnatFactSq_prime_pow (p : Nat.Primes) (e : ℕ) :
    pnatFactSq ((p : ℕ+) ^ e) = e.factorial := by
  apply Nat.cast_injective (R := ℝ)
  rw [pnatFactSq_cast_real, factWeight_prime_pow, Real.sq_sqrt (Nat.cast_nonneg _)]

/-- Complex prime-multiplicity product $\prod_{p \mid k} w_p^{a_p(k)}$ for $k \in \mathbb{N}_+$. -/
def pnatPrimeProd (w : Nat.Primes → ℂ) (k : ℕ+) : ℂ :=
  ∏ p ∈ primeFactorFinset k, w p ^ primeExp p k

theorem pnatPrimeProd_def (w : Nat.Primes → ℂ) (k : ℕ+) :
    pnatPrimeProd w k = ∏ p ∈ primeFactorFinset k, w p ^ primeExp p k := by rfl

/-- Real prime-multiplicity product $\prod_{p \mid k} r_p^{a_p(k)}$ for $k \in \mathbb{N}_+$. -/
def pnatRealPrimeProd (r : Nat.Primes → ℝ) (k : ℕ+) : ℝ :=
  ∏ p ∈ primeFactorFinset k, r p ^ primeExp p k

theorem pnatRealPrimeProd_def (r : Nat.Primes → ℝ) (k : ℕ+) :
    pnatRealPrimeProd r k = ∏ p ∈ primeFactorFinset k, r p ^ primeExp p k := by rfl

private abbrev mkPrime (p : ℕ) (hp : p.Prime) : Nat.Primes := ⟨p, hp⟩

private lemma prod_primeFactorFinset_eq_of_subset {α : Type*} [CommMonoid α]
    (f : Nat.Primes → α) {k : ℕ+} {S : Finset Nat.Primes} (hS : primeFactorFinset k ⊆ S) :
    (∏ p ∈ primeFactorFinset k, f p ^ primeExp p k) = ∏ p ∈ S, f p ^ primeExp p k :=
  Finset.prod_subset hS fun p _ hpk ↦ by
    rw [primeExp_eq_zero_of_not_dvd (mem_primeFactorFinset_iff.not.mp hpk), pow_zero]

private lemma primeFactorFinset_one_subset : primeFactorFinset 1 ⊆ (∅ : Finset Nat.Primes) :=
  fun p hp ↦ by
    rw [mem_primeFactorFinset_iff, PNat.dvd_one_iff] at hp
    exact False.elim (p.prop.ne_one (congrArg PNat.val hp))

private lemma primeFactorFinset_prime_subset (p : Nat.Primes) :
    primeFactorFinset (p : ℕ+) ⊆ ({p} : Finset Nat.Primes) := fun q hq ↦ by
  rw [mem_primeFactorFinset_iff, PNat.dvd_iff, Nat.Primes.coe_pnat_nat,
    Nat.Primes.coe_pnat_nat] at hq
  exact (p.prop.eq_one_or_self_of_dvd q hq).elim (fun h1 ↦ False.elim (q.prop.ne_one h1))
    fun hpq ↦ Finset.mem_singleton.mpr (Subtype.ext hpq)

private lemma primeFactorFinset_mul_subset (m n : ℕ+) :
    primeFactorFinset (m * n) ⊆ primeFactorFinset m ∪ primeFactorFinset n := fun p hp ↦ by
  rw [mem_primeFactorFinset_iff, PNat.dvd_iff, PNat.mul_coe, Nat.Primes.coe_pnat_nat] at hp
  exact (p.prop.dvd_mul.mp hp).elim
    (fun h ↦ Finset.subset_union_left (mem_primeFactorFinset_iff.mpr (PNat.dvd_iff.mpr h)))
    (fun h ↦ Finset.subset_union_right (mem_primeFactorFinset_iff.mpr (PNat.dvd_iff.mpr h)))

private lemma prod_primePow_prime {α : Type*} [CommMonoid α]
    (f : Nat.Primes → α) (p : Nat.Primes) :
    (∏ q ∈ primeFactorFinset (p : ℕ+), f q ^ primeExp q (p : ℕ+)) = f p := by
  rw [prod_primeFactorFinset_eq_of_subset f (primeFactorFinset_prime_subset p),
    Finset.prod_singleton, primeExp_prime, ite_eq_left rfl, pow_one]

private lemma prod_primePow_mul {α : Type*} [CommMonoid α]
    (f : Nat.Primes → α) (m n : ℕ+) :
    (∏ q ∈ primeFactorFinset (m * n), f q ^ primeExp q (m * n)) =
      (∏ q ∈ primeFactorFinset m, f q ^ primeExp q m) *
        (∏ q ∈ primeFactorFinset n, f q ^ primeExp q n) := by
  rw [prod_primeFactorFinset_eq_of_subset f (primeFactorFinset_mul_subset m n),
    prod_primeFactorFinset_eq_of_subset f Finset.subset_union_left,
    prod_primeFactorFinset_eq_of_subset f Finset.subset_union_right, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun q _hq ↦ by rw [primeExp_mul, pow_add]

/-- Representation of `pnatPrimeProd` over any superset of `primeFactorFinset k`. -/
theorem pnatPrimeProd_eq_prod_of_subset (w : Nat.Primes → ℂ) {k : ℕ+} {S : Finset Nat.Primes}
    (hS : primeFactorFinset k ⊆ S) :
    pnatPrimeProd w k = ∏ p ∈ S, w p ^ primeExp p k := by
  rw [pnatPrimeProd_def, prod_primeFactorFinset_eq_of_subset w hS]

/-- Representation of `pnatRealPrimeProd` over any superset of `primeFactorFinset k`. -/
theorem pnatRealPrimeProd_eq_prod_of_subset (r : Nat.Primes → ℝ) {k : ℕ+} {S : Finset Nat.Primes}
    (hS : primeFactorFinset k ⊆ S) :
    pnatRealPrimeProd r k = ∏ p ∈ S, r p ^ primeExp p k := by
  rw [pnatRealPrimeProd_def, prod_primeFactorFinset_eq_of_subset r hS]

@[simp, grind =] theorem pnatPrimeProd_one (w : Nat.Primes → ℂ) : pnatPrimeProd w 1 = 1 := by
  rw [pnatPrimeProd_eq_prod_of_subset w primeFactorFinset_one_subset, Finset.prod_empty]

@[simp, grind =] theorem pnatPrimeProd_const_one (k : ℕ+) : pnatPrimeProd (fun _ ↦ 1) k = 1 := by
  rw [pnatPrimeProd_def]; simp

@[simp, grind =] theorem pnatPrimeProd_prime (w : Nat.Primes → ℂ) (p : Nat.Primes) :
    pnatPrimeProd w (p : ℕ+) = w p := by rw [pnatPrimeProd_def]; exact prod_primePow_prime w p

/-- Complete multiplicativity of `pnatPrimeProd` in `k : ℕ+`. -/
theorem pnatPrimeProd_mul (w : Nat.Primes → ℂ) (m n : ℕ+) :
    pnatPrimeProd w (m * n) = pnatPrimeProd w m * pnatPrimeProd w n := by
  rw [pnatPrimeProd_def, pnatPrimeProd_def, pnatPrimeProd_def]; exact prod_primePow_mul w m n

/-- Coercion from `ℝ` to `ℂ` commutes with prime-multiplicity products. -/
theorem pnatPrimeProd_ofReal (r : Nat.Primes → ℝ) (k : ℕ+) :
    pnatPrimeProd (fun p ↦ (r p : ℂ)) k = (pnatRealPrimeProd r k : ℂ) := by
  rw [pnatPrimeProd_def, pnatRealPrimeProd_def, Complex.ofReal_prod]
  exact Finset.prod_congr rfl fun p _ ↦ (Complex.ofReal_pow (r p) (primeExp p k)).symm

/-- Norm of `pnatPrimeProd w k` equals `pnatRealPrimeProd (fun p ↦ ‖w p‖) k`. -/
theorem norm_pnatPrimeProd (w : Nat.Primes → ℂ) (k : ℕ+) :
    ‖pnatPrimeProd w k‖ = pnatRealPrimeProd (fun p ↦ ‖w p‖) k := by
  rw [pnatPrimeProd_def, pnatRealPrimeProd_def, norm_prod]
  exact Finset.prod_congr rfl fun p _ ↦ norm_pow (w p) (primeExp p k)

/-- Complex conjugation commutes with `pnatPrimeProd`. -/
theorem star_pnatPrimeProd (w : Nat.Primes → ℂ) (k : ℕ+) :
    star (pnatPrimeProd w k) = pnatPrimeProd (fun p ↦ star (w p)) k := by
  rw [pnatPrimeProd_def, pnatPrimeProd_def, star_prod]
  exact Finset.prod_congr rfl fun p _ ↦ star_pow (w p) (primeExp p k)

/-- Pointwise multiplication of prime weights distributes over `pnatPrimeProd`. -/
theorem pnatPrimeProd_mul_weights (w₁ w₂ : Nat.Primes → ℂ) (k : ℕ+) :
    pnatPrimeProd (fun p ↦ w₁ p * w₂ p) k = pnatPrimeProd w₁ k * pnatPrimeProd w₂ k := by
  rw [pnatPrimeProd_def, pnatPrimeProd_def, pnatPrimeProd_def, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun p _ ↦ mul_pow (w₁ p) (w₂ p) (primeExp p k)

@[simp, grind =] theorem pnatRealPrimeProd_one (r : Nat.Primes → ℝ) :
    pnatRealPrimeProd r 1 = 1 := by
  rw [pnatRealPrimeProd_eq_prod_of_subset r primeFactorFinset_one_subset, Finset.prod_empty]

@[simp, grind =] theorem pnatRealPrimeProd_const_one (k : ℕ+) :
    pnatRealPrimeProd (fun _ ↦ 1) k = 1 := by rw [pnatRealPrimeProd_def]; simp

@[simp, grind =] theorem pnatRealPrimeProd_prime (r : Nat.Primes → ℝ) (p : Nat.Primes) :
    pnatRealPrimeProd r (p : ℕ+) = r p := by
  rw [pnatRealPrimeProd_def]; exact prod_primePow_prime r p

/-- Complete multiplicativity of `pnatRealPrimeProd` in `k : ℕ+`. -/
theorem pnatRealPrimeProd_mul (r : Nat.Primes → ℝ) (m n : ℕ+) :
    pnatRealPrimeProd r (m * n) = pnatRealPrimeProd r m * pnatRealPrimeProd r n := by
  rw [pnatRealPrimeProd_def, pnatRealPrimeProd_def, pnatRealPrimeProd_def]
  exact prod_primePow_mul r m n

private lemma pnat_completely_multiplicative_eq {f g : ℕ+ → ℂ} (hf1 : f 1 = 1) (hg1 : g 1 = 1)
    (hfmul : ∀ m n : ℕ+, f (m * n) = f m * f n) (hgmul : ∀ m n : ℕ+, g (m * n) = g m * g n)
    (hprime : ∀ p : Nat.Primes, f (p : ℕ+) = g (p : ℕ+)) : ∀ k : ℕ+, f k = g k := by
  intro k
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (k : ℕ) = n := ⟨k, rfl⟩
  induction n using Nat.strong_induction_on generalizing k with
  | ind n ih =>
    rcases lt_trichotomy n 1 with hn1 | rfl | hn1
    · have hkpos : 0 < (k : ℕ) := k.prop; omega
    · have hk1 : k = 1 := PNat.coe_inj.mp hn; rw [hk1, hf1, hg1]
    · rw [← hn] at hn1
      set p := (k : ℕ).minFac
      have hp : p.Prime := Nat.minFac_prime hn1.ne'
      have hpk : p ∣ (k : ℕ) := Nat.minFac_dvd (k : ℕ)
      have hdiv_pos : 0 < (k : ℕ) / p := Nat.div_pos (Nat.le_of_dvd k.prop hpk) hp.pos
      have hdiv_lt : (k : ℕ) / p < n := hn ▸ Nat.div_lt_self k.prop hp.one_lt
      let q : Nat.Primes := mkPrime p hp
      let k' : ℕ+ := ⟨(k : ℕ) / p, hdiv_pos⟩
      have hk_eq : k = (q : ℕ+) * k' := PNat.coe_inj.mp (Nat.mul_div_cancel' hpk).symm
      rw [hk_eq, hfmul, hgmul, hprime q, ih ((k : ℕ) / p) hdiv_lt k' rfl]

/-- Factorization $\prod_{p \mid k} (p^{-s} z_p)^{a_p(k)} = k^{-s} \prod_{p \mid k} z_p^{a_p(k)}$.
-/
theorem cpow_neg_mul_pnatPrimeProd (s : ℂ) (z : Nat.Primes → ℂ) (k : ℕ+) :
    (k : ℂ) ^ (-s) * pnatPrimeProd z k = pnatPrimeProd (fun p ↦ (p : ℂ) ^ (-s) * z p) k := by
  refine pnat_completely_multiplicative_eq
    (f := fun k ↦ (k : ℂ) ^ (-s) * pnatPrimeProd z k)
    (g := pnatPrimeProd (fun p ↦ (p : ℂ) ^ (-s) * z p))
    (by simp) (by simp) (fun m n ↦ ?_) (fun m n ↦ ?_) (fun p ↦ ?_) k
  · have hmn : ((m * n : ℕ+) : ℂ) ^ (-s) = (m : ℂ) ^ (-s) * (n : ℂ) ^ (-s) := by
      rw [PNat.mul_coe, Nat.cast_mul]
      exact Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _) (-s)
    rw [hmn, pnatPrimeProd_mul]; ring
  · rw [pnatPrimeProd_mul]
  · rw [pnatPrimeProd_prime, pnatPrimeProd_prime, Nat.Primes.coe_pnat_nat]

/-- Prime-power reconstruction $\prod_{p \mid k} (p^{-s})^{a_p(k)} = k^{-s}$ in `ℂ`. -/
theorem pnatPrimeProd_cpow_neg (s : ℂ) (k : ℕ+) :
    pnatPrimeProd (fun p ↦ (p : ℂ) ^ (-s)) k = (k : ℂ) ^ (-s) := by
  simpa using (cpow_neg_mul_pnatPrimeProd s (fun _ ↦ 1) k).symm

/-- Real factorization $\prod_{p \mid k} (p^{-\sigma} r_p)^{a_p(k)} =
k^{-\sigma} \prod_{p \mid k} r_p^{a_p(k)}$. -/
theorem rpow_neg_mul_pnatRealPrimeProd (σ : ℝ) (r : Nat.Primes → ℝ) (k : ℕ+) :
    (k : ℝ) ^ (-σ) * pnatRealPrimeProd r k =
      pnatRealPrimeProd (fun p ↦ (p : ℝ) ^ (-σ) * r p) k := by
  have hc := cpow_neg_mul_pnatPrimeProd (σ : ℂ) (fun p ↦ (r p : ℂ)) k
  have hP1 := pnatPrimeProd_ofReal r k
  have hP2 : pnatPrimeProd (fun p ↦ (p : ℂ) ^ (-(σ : ℂ)) * (r p : ℂ)) k =
      (pnatRealPrimeProd (fun p ↦ (p : ℝ) ^ (-σ) * r p) k : ℂ) := by
    rw [← pnatPrimeProd_ofReal]
    refine congrArg (fun f ↦ pnatPrimeProd f k) (funext fun p ↦ ?_)
    rw [Complex.ofReal_mul, ← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg _),
      Complex.ofReal_neg]
  have hk_coe : ((k : ℂ) ^ (-(σ : ℂ))) = (((k : ℝ) ^ (-σ) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (Nat.cast_nonneg _)]
  rw [hP1, hP2, hk_coe, ← Complex.ofReal_mul, Complex.ofReal_inj] at hc
  exact hc

/-! ### Generalized prime zeta functions -/

/-- Generalized prime zeta function $P_n(s) = \sum_{k : \Omega(k) = n} k^{-s}$ for
$n \in \mathbb{N}$ and $s \in \mathbb{C}$. -/
def complexGenPrimeZeta (n : ℕ) (s : ℂ) : ℂ :=
  ∑' k : ℕ+, if primeOmega k = n then (k : ℂ) ^ (-s) else 0

theorem complexGenPrimeZeta_def (n : ℕ) (s : ℂ) :
    complexGenPrimeZeta n s = ∑' k : ℕ+, if primeOmega k = n then (k : ℂ) ^ (-s) else 0 := by rfl

/-- Real generalized prime zeta function $P_n(\sigma) = \sum_{k : \Omega(k) = n} k^{-\sigma}$
for $n \in \mathbb{N}$ and $\sigma \in \mathbb{R}$. -/
def realGenPrimeZeta (n : ℕ) (σ : ℝ) : ℝ :=
  ∑' k : ℕ+, if primeOmega k = n then (k : ℝ) ^ (-σ) else 0

theorem realGenPrimeZeta_def (n : ℕ) (σ : ℝ) :
    realGenPrimeZeta n σ = ∑' k : ℕ+, if primeOmega k = n then (k : ℝ) ^ (-σ) else 0 := by rfl

/-- Weighted generalized prime zeta function
$P_n(s, z) = \sum_{k : \Omega(k) = n} k^{-s} \prod_{p \mid k} z_p^{a_p(k)}$. -/
def weightedGenPrimeZeta (n : ℕ) (s : ℂ) (z : Nat.Primes → ℂ) : ℂ :=
  ∑' k : ℕ+, if primeOmega k = n then (k : ℂ) ^ (-s) * pnatPrimeProd z k else 0

theorem weightedGenPrimeZeta_def (n : ℕ) (s : ℂ) (z : Nat.Primes → ℂ) :
    weightedGenPrimeZeta n s z =
      ∑' k : ℕ+, if primeOmega k = n then (k : ℂ) ^ (-s) * pnatPrimeProd z k else 0 := by rfl

/-- Unit weights reduce `weightedGenPrimeZeta` to `complexGenPrimeZeta`. -/
theorem weightedGenPrimeZeta_const_one (n : ℕ) (s : ℂ) :
    weightedGenPrimeZeta n s (fun _p ↦ 1) = complexGenPrimeZeta n s := by
  simp [weightedGenPrimeZeta_def, complexGenPrimeZeta_def]

/-- Restriction of `complexGenPrimeZeta` to real arguments agrees with `realGenPrimeZeta`. -/
theorem complexGenPrimeZeta_ofReal (n : ℕ) (σ : ℝ) :
    complexGenPrimeZeta n σ = (realGenPrimeZeta n σ : ℂ) := by
  rw [complexGenPrimeZeta_def, realGenPrimeZeta_def, Complex.ofReal_tsum]
  refine tsum_congr fun k ↦ ?_
  split_ifs with hk
  · rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_neg]
  · simp

private def sectorPrimeSum (w : Nat.Primes → ℂ) (n : ℕ) : ℂ :=
  ∑' k : ℕ+, if primeOmega k = n then pnatPrimeProd w k else 0

private lemma weightedGenPrimeZeta_eq_sectorPrimeSum (n : ℕ) (s : ℂ) (z : Nat.Primes → ℂ) :
    weightedGenPrimeZeta n s z = sectorPrimeSum (fun p ↦ (p : ℂ) ^ (-s) * z p) n := by
  rw [weightedGenPrimeZeta_def, sectorPrimeSum]
  refine tsum_congr fun k ↦ ?_
  split_ifs
  · exact cpow_neg_mul_pnatPrimeProd s z k
  · rfl

private lemma sectorPrimeSum_zero (w : Nat.Primes → ℂ) : sectorPrimeSum w 0 = 1 := by
  rw [sectorPrimeSum]
  have h : (fun k : ℕ+ ↦ if primeOmega k = 0 then pnatPrimeProd w k else 0) =
      fun k : ℕ+ ↦ if k = 1 then pnatPrimeProd w k else 0 := by
    ext k; simp
  rw [h, tsum_ite_eq, pnatPrimeProd_one]

private def primesEquivOmegaOne : Nat.Primes ≃ (primeOmega ⁻¹' {1}) where
  toFun p := ⟨(p : ℕ+), primeOmega_prime p⟩
  invFun k := mkPrime (k.1 : ℕ) ((primeOmega_eq_one_iff k.1).mp k.2)
  left_inv _p := Subtype.ext rfl
  right_inv _k := Subtype.ext (Subtype.ext rfl)

private lemma sectorPrimeSum_one (w : Nat.Primes → ℂ) :
    sectorPrimeSum w 1 = ∑' p : Nat.Primes, w p := by
  rw [sectorPrimeSum]
  have hsub : (∑' k : (primeOmega ⁻¹' {1}), pnatPrimeProd w k.1) =
      ∑' k : ℕ+, if primeOmega k = 1 then pnatPrimeProd w k else 0 := by
    rw [_root_.tsum_subtype]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : primeOmega k = 1 <;> simp [hk]
  rw [← hsub, ← primesEquivOmegaOne.tsum_eq]
  exact tsum_congr (pnatPrimeProd_prime w)

private lemma sum_finset_norm_pnatPrimeProd_le (w : Nat.Primes → ℂ)
    (hw : Summable (fun p : Nat.Primes ↦ ‖w p‖)) :
    ∀ (n : ℕ) (s : Finset ℕ+), (∀ k ∈ s, primeOmega k = n) →
      ∑ k ∈ s, ‖pnatPrimeProd w k‖ ≤ (∑' p : Nat.Primes, ‖w p‖) ^ n := by
  intro n
  induction n with
  | zero =>
    intro s hs
    have hs1 : s ⊆ ({1} : Finset ℕ+) :=
      fun k hk ↦ Finset.mem_singleton.mpr ((primeOmega_eq_zero_iff k).mp (hs k hk))
    have hle : ∑ k ∈ s, ‖pnatPrimeProd w k‖ ≤ ∑ k ∈ ({1} : Finset ℕ+), ‖pnatPrimeProd w k‖ :=
      Finset.sum_le_sum_of_subset_of_nonneg hs1 (fun _k _hk _hks ↦ norm_nonneg _)
    simpa using hle
  | succ n ih =>
    intro s hs
    have hk_gt : ∀ k ∈ s, 1 < (k : ℕ) := by
      intro k hk
      have hne : k ≠ 1 := fun h ↦ by have h0 := hs k hk; rw [h, primeOmega_one] at h0; omega
      have hne1 : (k : ℕ) ≠ 1 := fun h ↦ hne (PNat.coe_inj.mp h)
      have hpos : 0 < (k : ℕ) := k.prop; omega
    let headP : ∀ k ∈ s, Nat.Primes := fun k hk ↦
      mkPrime (k : ℕ).minFac (Nat.minFac_prime (hk_gt k hk).ne')
    let tailK : ∀ k ∈ s, ℕ+ := fun k hk ↦
      ⟨(k : ℕ) / (k : ℕ).minFac, Nat.div_pos (Nat.le_of_dvd k.prop (Nat.minFac_dvd (k : ℕ)))
        (Nat.minFac_prime (hk_gt k hk).ne').pos⟩
    have hsplit : ∀ k (hk : k ∈ s), k = (headP k hk : ℕ+) * tailK k hk :=
      fun k hk ↦ PNat.coe_inj.mp (Nat.mul_div_cancel' (Nat.minFac_dvd (k : ℕ))).symm
    have htail_om : ∀ k (hk : k ∈ s), primeOmega (tailK k hk) = n := fun k hk ↦ by
      have h := hs k hk; rw [hsplit k hk, primeOmega_mul, primeOmega_prime] at h; omega
    let P : Finset Nat.Primes := s.attach.image (fun x ↦ headP x.1 x.2)
    let T : Finset ℕ+ := s.attach.image (fun x ↦ tailK x.1 x.2)
    have hT_om : ∀ m ∈ T, primeOmega m = n := by
      rintro m hm; rcases Finset.mem_image.mp hm with ⟨⟨k, hk⟩, _hx, rfl⟩; exact htail_om k hk
    let f : ℕ+ → Nat.Primes × ℕ+ := fun k ↦
      if hk : k ∈ s then (headP k hk, tailK k hk) else (mkPrime 2 Nat.prime_two, 1)
    have hf_inj : Set.InjOn f s := by
      intro k₁ hk₁ k₂ hk₂ heq
      have hk₁' : k₁ ∈ s := Finset.mem_coe.mp hk₁
      have hk₂' : k₂ ∈ s := Finset.mem_coe.mp hk₂
      dsimp only [f] at heq
      rw [dite_eq_left hk₁', dite_eq_left hk₂', Prod.mk.injEq] at heq
      rw [hsplit k₁ hk₁', hsplit k₂ hk₂', heq.1, heq.2]
    have hf_mem : ∀ k ∈ s, f k ∈ P ×ˢ T := by
      intro k hk; dsimp only [f, P, T]; rw [dite_eq_left hk, Finset.mem_product]
      exact ⟨Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩,
        Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_attach _ _, rfl⟩⟩
    let g : Nat.Primes × ℕ+ → ℝ := fun pm ↦ ‖w pm.1‖ * ‖pnatPrimeProd w pm.2‖
    have hf_val : ∀ k ∈ s, ‖pnatPrimeProd w k‖ = g (f k) := by
      intro k hk; dsimp only [f, g]; rw [dite_eq_left hk]
      conv_lhs => rw [hsplit k hk]
      rw [pnatPrimeProd_mul, pnatPrimeProd_prime, norm_mul]
    have hsum_le : ∑ k ∈ s, ‖pnatPrimeProd w k‖ ≤ ∑ pm ∈ P ×ˢ T, g pm := by
      rw [Finset.sum_congr rfl hf_val, ← Finset.sum_image hf_inj]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.mpr hf_mem)
        (fun _pm _hpm _hpms ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    rw [Finset.sum_product] at hsum_le
    dsimp only [g] at hsum_le
    rw [← Finset.sum_mul_sum] at hsum_le
    calc ∑ k ∈ s, ‖pnatPrimeProd w k‖
      _ ≤ (∑ p ∈ P, ‖w p‖) * (∑ m ∈ T, ‖pnatPrimeProd w m‖) := hsum_le
      _ ≤ (∑' p : Nat.Primes, ‖w p‖) * (∑' p : Nat.Primes, ‖w p‖) ^ n :=
          mul_le_mul (hw.sum_le_tsum P fun _p _hp ↦ norm_nonneg _) (ih T hT_om)
            (Finset.sum_nonneg fun _m _hm ↦ norm_nonneg _) (tsum_nonneg fun _p ↦ norm_nonneg _)
      _ = (∑' p : Nat.Primes, ‖w p‖) ^ (n + 1) := (pow_succ' _ n).symm

private lemma summable_sectorPrimeSum {w : Nat.Primes → ℂ}
    (hw : Summable (fun p : Nat.Primes ↦ ‖w p‖)) (n : ℕ) :
    Summable (fun k : ℕ+ ↦ if primeOmega k = n then pnatPrimeProd w k else 0) := by
  refine Summable.of_norm (summable_of_sum_le (c := (∑' p : Nat.Primes, ‖w p‖) ^ n)
    (fun k ↦ norm_nonneg _) fun u ↦ ?_)
  let s := u.filter (fun k ↦ primeOmega k = n)
  have hsum : ∑ k ∈ u, ‖if primeOmega k = n then pnatPrimeProd w k else 0‖ =
      ∑ k ∈ s, ‖pnatPrimeProd w k‖ := by
    rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun k _hk ↦ by split_ifs <;> simp
  rw [hsum]
  exact sum_finset_norm_pnatPrimeProd_le w hw n s (fun k hk ↦ (Finset.mem_filter.mp hk).2)

private def mulPrimes : Nat.Primes × Nat.Primes → ℕ+ := fun pq ↦ (pq.1 : ℕ+) * (pq.2 : ℕ+)
private def sqPrime : Nat.Primes → ℕ+ := fun p ↦ (p : ℕ+) ^ 2

private lemma mulPrimes_omega (pq : Nat.Primes × Nat.Primes) : primeOmega (mulPrimes pq) = 2 := by
  rw [mulPrimes, primeOmega_mul, primeOmega_prime, primeOmega_prime]

private lemma sqPrime_omega (p : Nat.Primes) : primeOmega (sqPrime p) = 2 := by
  rw [sqPrime, primeOmega_pow, primeOmega_prime, mul_one]

private lemma mulPrimes_prod (w : Nat.Primes → ℂ) (pq : Nat.Primes × Nat.Primes) :
    w pq.1 * w pq.2 = pnatPrimeProd w (mulPrimes pq) := by
  rw [mulPrimes, pnatPrimeProd_mul, pnatPrimeProd_prime, pnatPrimeProd_prime]

private lemma sqPrime_prod (w : Nat.Primes → ℂ) (p : Nat.Primes) :
    w p ^ 2 = pnatPrimeProd w (sqPrime p) := by
  have h : sqPrime p = mulPrimes (p, p) := by simp [sqPrime, mulPrimes, sq]
  rw [h, ← mulPrimes_prod, sq]

private lemma exists_prime_mul_of_primeOmega_eq_two (k : ℕ+) (hk2 : primeOmega k = 2) :
    ∃ p₀ q₀ : Nat.Primes, (k : ℕ) = (p₀ : ℕ) * (q₀ : ℕ) := by
  have hk_gt : 1 < (k : ℕ) := by
    have hne1 : (k : ℕ) ≠ 1 := fun h ↦ by
      have hk1 : k = 1 := PNat.coe_inj.mp h; rw [hk1, primeOmega_one] at hk2; omega
    have hpos : 0 < (k : ℕ) := k.prop; omega
  let p₀ : Nat.Primes := mkPrime (k : ℕ).minFac (Nat.minFac_prime hk_gt.ne')
  have hp₀_dvd : (p₀ : ℕ) ∣ (k : ℕ) := Nat.minFac_dvd (k : ℕ)
  let q₀_nat : ℕ+ := ⟨(k : ℕ) / (p₀ : ℕ),
    Nat.div_pos (Nat.le_of_dvd k.prop hp₀_dvd) p₀.prop.pos⟩
  have hk_eq : k = (p₀ : ℕ+) * q₀_nat := PNat.coe_inj.mp (Nat.mul_div_cancel' hp₀_dvd).symm
  have hq₀_prime : (q₀_nat : ℕ).Prime := by
    rw [← primeOmega_eq_one_iff]
    have h := hk2; rw [hk_eq, primeOmega_mul, primeOmega_prime] at h; omega
  exact ⟨p₀, mkPrime (q₀_nat : ℕ) hq₀_prime, congrArg Subtype.val hk_eq⟩

private lemma fiber_sum_mulPrimes_add_sqPrime (w : Nat.Primes → ℂ) (k : ℕ+) :
    (∑' pq : mulPrimes ⁻¹' {k}, w pq.1.1 * w pq.1.2) +
      (∑' p : sqPrime ⁻¹' {k}, w p.1 ^ 2) =
    if primeOmega k = 2 then 2 * pnatPrimeProd w k else 0 := by
  by_cases hk2 : primeOmega k = 2
  · rw [ite_eq_left hk2]
    have h1 : ∀ pq : mulPrimes ⁻¹' {k}, w pq.1.1 * w pq.1.2 = pnatPrimeProd w k := by
      rintro ⟨pq, hpq⟩; rw [Set.mem_preimage, Set.mem_singleton_iff] at hpq
      rw [mulPrimes_prod, hpq]
    have h2 : ∀ p : sqPrime ⁻¹' {k}, w p.1 ^ 2 = pnatPrimeProd w k := by
      rintro ⟨p, hp⟩; rw [Set.mem_preimage, Set.mem_singleton_iff] at hp
      rw [sqPrime_prod, hp]
    simp_rw [h1, h2]
    obtain ⟨p₀, q₀, hk_mul⟩ := exists_prime_mul_of_primeOmega_eq_two k hk2
    have hmem_mul : ∀ pq : Nat.Primes × Nat.Primes,
        pq ∈ mulPrimes ⁻¹' {k} ↔ pq = (p₀, q₀) ∨ pq = (q₀, p₀) := by
      intro pq; rw [Set.mem_preimage, Set.mem_singleton_iff, ← PNat.coe_inj]
      change (pq.1 : ℕ) * (pq.2 : ℕ) = (k : ℕ) ↔ pq = (p₀, q₀) ∨ pq = (q₀, p₀)
      rw [hk_mul]
      constructor
      · intro hpq
        rcases pq.1.prop.dvd_mul.mp ⟨pq.2, hpq.symm⟩ with h1 | h1
        · have hp1 : pq.1 = p₀ :=
            Subtype.ext ((p₀.prop.eq_one_or_self_of_dvd _ h1).resolve_left pq.1.prop.ne_one)
          rw [hp1] at hpq
          exact Or.inl (Prod.ext hp1 (Subtype.ext (Nat.eq_of_mul_eq_mul_left p₀.prop.pos hpq)))
        · have hp1 : pq.1 = q₀ :=
            Subtype.ext ((q₀.prop.eq_one_or_self_of_dvd _ h1).resolve_left pq.1.prop.ne_one)
          rw [hp1, mul_comm (p₀ : ℕ) (q₀ : ℕ)] at hpq
          exact Or.inr (Prod.ext hp1 (Subtype.ext (Nat.eq_of_mul_eq_mul_left q₀.prop.pos hpq)))
      · rintro (rfl | rfl)
        · rfl
        · exact mul_comm _ _
    have hmem_sq : ∀ p : Nat.Primes, p ∈ sqPrime ⁻¹' {k} ↔ p = p₀ ∧ p₀ = q₀ := by
      intro p; rw [Set.mem_preimage, Set.mem_singleton_iff]
      constructor
      · intro hp
        have hp_pair : (p, p) ∈ mulPrimes ⁻¹' {k} := by
          rw [Set.mem_preimage, Set.mem_singleton_iff, ← PNat.coe_inj]
          change (p : ℕ) * (p : ℕ) = (k : ℕ); rw [← sq, ← hp]; rfl
        rcases (hmem_mul (p, p)).mp hp_pair with h | h <;> simp only [Prod.mk.injEq] at h
        · exact ⟨h.1, h.1.symm.trans h.2⟩
        · exact ⟨h.2, h.2.symm.trans h.1⟩
      · rintro ⟨rfl, hpq⟩
        exact PNat.coe_inj.mp (by change (p : ℕ) ^ 2 = (k : ℕ); rw [hk_mul, ← hpq, sq])
    by_cases hpq : p₀ = q₀
    · let e1 : Unit ≃ (mulPrimes ⁻¹' {k}) :=
        { toFun := fun _u ↦ ⟨(p₀, p₀), (hmem_mul (p₀, p₀)).mpr (Or.inl (hpq ▸ rfl))⟩
          invFun := fun _pq ↦ (), left_inv := fun u ↦ by cases u; rfl
          right_inv := fun ⟨pq, hpq'⟩ ↦ Subtype.ext (by
            rcases (hmem_mul pq).mp hpq' with h | h <;> simp [h, hpq]) }
      let e2 : Unit ≃ (sqPrime ⁻¹' {k}) :=
        { toFun := fun _u ↦ ⟨p₀, (hmem_sq p₀).mpr ⟨rfl, hpq⟩⟩
          invFun := fun _p ↦ (), left_inv := fun u ↦ by cases u; rfl
          right_inv := fun ⟨p, hp'⟩ ↦ Subtype.ext ((hmem_sq p).mp hp').1.symm }
      have hs1 : (∑' _pq : mulPrimes ⁻¹' {k}, pnatPrimeProd w k) = pnatPrimeProd w k := by
        rw [← e1.tsum_eq (fun _pq ↦ pnatPrimeProd w k), tsum_fintype, Fintype.sum_unique]
      have hs2 : (∑' _p : sqPrime ⁻¹' {k}, pnatPrimeProd w k) = pnatPrimeProd w k := by
        rw [← e2.tsum_eq (fun _p ↦ pnatPrimeProd w k), tsum_fintype, Fintype.sum_unique]
      rw [hs1, hs2, two_mul]
    · have h_empty2 : IsEmpty (sqPrime ⁻¹' {k}) := ⟨fun ⟨p, hp'⟩ ↦ hpq ((hmem_sq p).mp hp').2⟩
      have hs2 : (∑' _p : sqPrime ⁻¹' {k}, pnatPrimeProd w k) = 0 := tsum_empty
      let e : Bool ≃ (mulPrimes ⁻¹' {k}) :=
        { toFun := fun b ↦ if b then ⟨(p₀, q₀), (hmem_mul _).mpr (Or.inl rfl)⟩
            else ⟨(q₀, p₀), (hmem_mul _).mpr (Or.inr rfl)⟩
          invFun := fun pq ↦ decide (pq.1 = (p₀, q₀))
          left_inv := fun b ↦ by cases b <;> simp [Ne.symm hpq]
          right_inv := fun ⟨pq, hpq'⟩ ↦ by
            rcases (hmem_mul pq).mp hpq' with h | h <;> simp [h, Ne.symm hpq] }
      have hs1 : (∑' _pq : mulPrimes ⁻¹' {k}, pnatPrimeProd w k) = 2 * pnatPrimeProd w k := by
        rw [← e.tsum_eq (fun _pq ↦ pnatPrimeProd w k), tsum_bool, two_mul]
      rw [hs1, hs2, add_zero]
  · rw [ite_eq_right hk2]
    have h1 : IsEmpty (mulPrimes ⁻¹' {k}) :=
      ⟨fun ⟨pq, hpq⟩ ↦ hk2 (by rw [Set.mem_preimage, Set.mem_singleton_iff] at hpq
                               rw [← hpq, mulPrimes_omega])⟩
    have h2 : IsEmpty (sqPrime ⁻¹' {k}) :=
      ⟨fun ⟨p, hp⟩ ↦ hk2 (by rw [Set.mem_preimage, Set.mem_singleton_iff] at hp
                             rw [← hp, sqPrime_omega])⟩
    simp

private lemma sectorPrimeSum_two {w : Nat.Primes → ℂ}
    (hw : Summable (fun p : Nat.Primes ↦ ‖w p‖)) :
    sectorPrimeSum w 2 =
      (1 / 2 : ℂ) * ((∑' p : Nat.Primes, w p) ^ 2 + ∑' p : Nat.Primes, w p ^ 2) := by
  have hw_sum : Summable w := hw.of_norm
  have hprod_sum : Summable (fun pq : Nat.Primes × Nat.Primes ↦ w pq.1 * w pq.2) :=
    summable_mul_of_summable_norm hw hw
  have hprod_norm : Summable (fun pq : Nat.Primes × Nat.Primes ↦ ‖w pq.1‖ * ‖w pq.2‖) :=
    summable_mul_of_summable_norm hw.norm hw.norm
  have hsq_norm : Summable (fun p : Nat.Primes ↦ ‖w p ^ 2‖) := by
    have hdiag : (fun p : Nat.Primes ↦ ‖w p ^ 2‖) =
        (fun pq : Nat.Primes × Nat.Primes ↦ ‖w pq.1‖ * ‖w pq.2‖) ∘ (fun p ↦ (p, p)) := by
      ext p; simp [sq]
    rw [hdiag]; exact hprod_norm.comp_injective (fun _p₁ _p₂ h ↦ (Prod.ext_iff.mp h).1)
  have hsq_sum : Summable (fun p : Nat.Primes ↦ w p ^ 2) := hsq_norm.of_norm
  have hadd :=
    (hprod_sum.hasSum.tsum_fiberwise mulPrimes).add (hsq_sum.hasSum.tsum_fiberwise sqPrime)
  have hcongr : (fun k : ℕ+ ↦ (∑' pq : mulPrimes ⁻¹' {k}, w pq.1.1 * w pq.1.2) +
      (∑' p : sqPrime ⁻¹' {k}, w p.1 ^ 2)) =
      fun k : ℕ+ ↦ 2 * (if primeOmega k = 2 then pnatPrimeProd w k else 0) := by
    ext k; rw [fiber_sum_mulPrimes_add_sqPrime]; split_ifs <;> ring
  rw [hcongr] at hadd
  have htsum := hadd.tsum_eq
  rw [tsum_mul_left, ← sectorPrimeSum, ← hw_sum.tsum_mul_tsum hw_sum hprod_sum, ← sq] at htsum
  calc sectorPrimeSum w 2
    _ = (1 / 2 : ℂ) * (2 * sectorPrimeSum w 2) := by ring
    _ = (1 / 2 : ℂ) * ((∑' p : Nat.Primes, w p) ^ 2 + ∑' p : Nat.Primes, w p ^ 2) := by rw [htsum]

/-- Absolute summability of the defining series of $P_n(s, z)$ whenever $\sum_p |p^{-s} z_p| <
\infty$. -/
theorem summable_weightedGenPrimeZeta (n : ℕ) {s : ℂ} {z : Nat.Primes → ℂ}
    (hz : Summable (fun p : Nat.Primes ↦ ‖(p : ℂ) ^ (-s) * z p‖)) :
    Summable
      (fun k : ℕ+ ↦ if primeOmega k = n then (k : ℂ) ^ (-s) * pnatPrimeProd z k else 0) := by
  have hcongr :
      (fun k : ℕ+ ↦ if primeOmega k = n then (k : ℂ) ^ (-s) * pnatPrimeProd z k else 0) =
      fun k : ℕ+ ↦
        if primeOmega k = n then pnatPrimeProd (fun p ↦ (p : ℂ) ^ (-s) * z p) k else 0 := by
    ext k
    split_ifs with hk
    · exact cpow_neg_mul_pnatPrimeProd s z k
    · rfl
  rw [hcongr]
  exact summable_sectorPrimeSum hz n

@[simp, grind =] theorem weightedGenPrimeZeta_zero (s : ℂ) (z : Nat.Primes → ℂ) :
    weightedGenPrimeZeta 0 s z = 1 := by
  rw [weightedGenPrimeZeta_eq_sectorPrimeSum, sectorPrimeSum_zero]

@[simp, grind =] theorem weightedGenPrimeZeta_one (s : ℂ) (z : Nat.Primes → ℂ) :
    weightedGenPrimeZeta 1 s z = ∑' p : Nat.Primes, (p : ℂ) ^ (-s) * z p := by
  rw [weightedGenPrimeZeta_eq_sectorPrimeSum, sectorPrimeSum_one]

/-- Second-sector identity $P_2(s, z) = \frac{1}{2}(P_1(s, z)^2 + P_1(2s, z^2))$ with squared
prime weights $(z^2)_p = z_p^2$ in the diagonal contribution. -/
theorem weightedGenPrimeZeta_two {s : ℂ} {z : Nat.Primes → ℂ}
    (hz : Summable (fun p : Nat.Primes ↦ ‖(p : ℂ) ^ (-s) * z p‖)) :
    weightedGenPrimeZeta 2 s z =
      (1 / 2 : ℂ) * (weightedGenPrimeZeta 1 s z ^ 2 +
        weightedGenPrimeZeta 1 (2 * s) (fun p ↦ z p ^ 2)) := by
  rw [weightedGenPrimeZeta_eq_sectorPrimeSum, sectorPrimeSum_two hz, weightedGenPrimeZeta_one,
    weightedGenPrimeZeta_one]
  congr 2; refine tsum_congr fun p ↦ ?_
  have hp : ((p : ℂ) ^ (-s)) ^ 2 = (p : ℂ) ^ (-(2 * s)) := by rw [← Complex.cpow_nat_mul]; ring_nf
  calc ((p : ℂ) ^ (-s) * z p) ^ 2
    _ = ((p : ℂ) ^ (-s)) ^ 2 * z p ^ 2 := by ring
    _ = (p : ℂ) ^ (-(2 * s)) * z p ^ 2 := by rw [hp]

/-- Summability of the defining series of $P_n(s)$ for $\mathrm{Re}(s) > 1$. -/
theorem summable_complexGenPrimeZeta (n : ℕ) {s : ℂ} (hs : 1 < s.re) :
    Summable (fun k : ℕ+ ↦ if primeOmega k = n then (k : ℂ) ^ (-s) else 0) := by
  have hz : Summable (fun p : Nat.Primes ↦ ‖(p : ℂ) ^ (-s) * (1 : ℂ)‖) := by
    simpa only [mul_one] using (Complex.summable_prime_cpow_neg_iff.mpr hs).norm
  simpa only [pnatPrimeProd_const_one, mul_one] using summable_weightedGenPrimeZeta n hz

/-- Summability of the defining series of $P_n(\sigma)$ for $\sigma > 1$. -/
theorem summable_realGenPrimeZeta (n : ℕ) {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun k : ℕ+ ↦ if primeOmega k = n then (k : ℝ) ^ (-σ) else 0) := by
  rw [← Complex.summable_ofReal]
  refine (summable_complexGenPrimeZeta n (by simpa using hσ : 1 < (σ : ℂ).re)).congr fun k ↦ ?_
  split_ifs
  · rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_neg]
  · simp

@[simp, grind =] theorem complexGenPrimeZeta_zero (s : ℂ) : complexGenPrimeZeta 0 s = 1 := by
  rw [← weightedGenPrimeZeta_const_one, weightedGenPrimeZeta_zero]

@[simp, grind =] theorem complexGenPrimeZeta_one (s : ℂ) :
    complexGenPrimeZeta 1 s = Complex.primeZeta s := by
  rw [← weightedGenPrimeZeta_const_one, weightedGenPrimeZeta_one, Complex.primeZeta_def]; simp

@[simp, grind =] theorem realGenPrimeZeta_zero (σ : ℝ) : realGenPrimeZeta 0 σ = 1 := by
  rw [← Complex.ofReal_inj, ← complexGenPrimeZeta_ofReal, complexGenPrimeZeta_zero,
    Complex.ofReal_one]

@[simp, grind =] theorem realGenPrimeZeta_one (σ : ℝ) :
    realGenPrimeZeta 1 σ = Real.primeZeta σ := by
  rw [← Complex.ofReal_inj, ← complexGenPrimeZeta_ofReal, complexGenPrimeZeta_one,
    Complex.primeZeta_ofReal]

/-- Second-sector identity $P_2(s) = \frac{1}{2}(P_1(s)^2 + P_1(2s))$ for $\mathrm{Re}(s) > 1$. -/
theorem complexGenPrimeZeta_two {s : ℂ} (hs : 1 < s.re) :
    complexGenPrimeZeta 2 s =
      (1 / 2 : ℂ) * (Complex.primeZeta s ^ 2 + Complex.primeZeta (2 * s)) := by
  have hz : Summable (fun p : Nat.Primes ↦ ‖(p : ℂ) ^ (-s) * (1 : ℂ)‖) := by
    simpa only [mul_one] using (Complex.summable_prime_cpow_neg_iff.mpr hs).norm
  have h := weightedGenPrimeZeta_two hz
  rw [weightedGenPrimeZeta_const_one] at h; rw [h]; simp [Complex.primeZeta_def]

/-- Real second-sector identity $P_2(\sigma) = \frac{1}{2}(P_1(\sigma)^2 + P_1(2\sigma))$ for
$\sigma > 1$. -/
theorem realGenPrimeZeta_two {σ : ℝ} (hσ : 1 < σ) :
    realGenPrimeZeta 2 σ = (1 / 2 : ℝ) * (Real.primeZeta σ ^ 2 + Real.primeZeta (2 * σ)) := by
  rw [← Complex.ofReal_inj, ← complexGenPrimeZeta_ofReal,
    complexGenPrimeZeta_two (by simpa using hσ : 1 < (σ : ℂ).re)]
  have h2 : ((2 * σ : ℝ) : ℂ) = 2 * (σ : ℂ) := by push_cast; rfl
  rw [← h2, Complex.primeZeta_ofReal, Complex.primeZeta_ofReal]; push_cast; rfl

/-- Strict inequality $P_1(2\sigma) < P_2(\sigma)$ for every $\sigma > 1$. -/
theorem realPrimeZeta_two_mul_lt_genPrimeZeta_two {σ : ℝ} (hσ : 1 < σ) :
    Real.primeZeta (2 * σ) < realGenPrimeZeta 2 σ := by
  rw [realGenPrimeZeta_two hσ]
  have hsum : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-σ)) :=
    Real.summable_prime_rpow_neg_iff.mpr hσ
  let g : Nat.Primes × Nat.Primes → ℝ := fun pq ↦ (pq.1 : ℝ) ^ (-σ) * (pq.2 : ℝ) ^ (-σ)
  have hprod_sum : Summable g := summable_mul_of_summable_norm hsum.norm hsum.norm
  let diag : Nat.Primes → Nat.Primes × Nat.Primes := fun p ↦ (p, p)
  have hnot_range : (mkPrime 2 Nat.prime_two, mkPrime 3 Nat.prime_three) ∉ Set.range diag := by
    rintro ⟨p, hp⟩
    have h23 : (2 : ℕ) = 3 :=
      congrArg Subtype.val ((Prod.ext_iff.mp hp).1.symm.trans (Prod.ext_iff.mp hp).2)
    omega
  have hind_eq : (∑' p : Nat.Primes, (p : ℝ) ^ (-(2 * σ))) =
      ∑' pq : Nat.Primes × Nat.Primes, (Set.range diag).indicator g pq := by
    have hdiag_eq : (fun p : Nat.Primes ↦ (p : ℝ) ^ (-(2 * σ))) = fun p ↦ g (diag p) := by
      ext p; simp only [diag, g]; rw [← Real.rpow_add (Nat.cast_pos.mpr p.prop.pos)]; ring_nf
    rw [hdiag_eq, ← tsum_range g (fun _ _ h ↦ (Prod.ext_iff.mp h).1), _root_.tsum_subtype]
  have hind_le : ∀ pq : Nat.Primes × Nat.Primes, (Set.range diag).indicator g pq ≤ g pq :=
    fun pq ↦ by
      by_cases hpq : pq ∈ Set.range diag
      · rw [Set.indicator_of_mem hpq]
      · rw [Set.indicator_of_notMem hpq]; dsimp only [g]; positivity
  have hind_lt : (Set.range diag).indicator g (mkPrime 2 Nat.prime_two, mkPrime 3 Nat.prime_three) <
      g (mkPrime 2 Nat.prime_two, mkPrime 3 Nat.prime_three) := by
    rw [Set.indicator_of_notMem hnot_range]; dsimp only [g]; positivity
  have hlt_sq : Real.primeZeta (2 * σ) < Real.primeZeta σ ^ 2 := by
    rw [Real.primeZeta_def, Real.primeZeta_def, sq, hsum.tsum_mul_tsum hsum hprod_sum, hind_eq]
    exact (hprod_sum.indicator (Set.range diag)).tsum_lt_tsum hind_le hind_lt hprod_sum
  linarith

/-- Concrete counterexample showing that the weighted second-sector identity requires squaring the
prime weights $z_p \mapsto z_p^2$ in the diagonal term: at $s = 2$ and constant weights $z_p = 2$,
all convergence and nonvanishing conditions hold, yet
$P_2(2, z) \ne \frac{1}{2}(P_1(2, z)^2 + P_1(4, z))$. -/
theorem weightedGenPrimeZeta_two_counterexample :
    let s : ℂ := 2
    let z : Nat.Primes → ℂ := fun _p ↦ 2
    1 < s.re ∧ (∀ p : Nat.Primes, z p ≠ 0) ∧
      Summable (fun p : Nat.Primes ↦ ‖(p : ℂ) ^ (-s) * z p‖) ∧
      Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2) ∧
      weightedGenPrimeZeta 2 s z ≠
        (1 / 2 : ℂ) * (weightedGenPrimeZeta 1 s z ^ 2 + weightedGenPrimeZeta 1 (2 * s) z) := by
  intro s z
  have hsum1 : Summable (fun p : Nat.Primes ↦ ‖(p : ℂ) ^ (-s) * z p‖) :=
    ((Real.summable_prime_rpow_neg_iff.mpr one_lt_two).mul_right 2).congr fun p ↦ by
      rw [norm_mul, ← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr p.prop.pos)]; simp [s, z]
  have hsum2 : Summable (fun p : Nat.Primes ↦ (p : ℝ) ^ (-2 * s.re) * ‖z p‖ ^ 2) :=
    ((Real.summable_prime_rpow_neg_iff.mpr (by norm_num : (1 : ℝ) < 4)).mul_right 4).congr
      fun p ↦ by norm_num [s, z]
  refine ⟨by simp [s], fun _ ↦ two_ne_zero, hsum1, hsum2, ?_⟩
  rw [weightedGenPrimeZeta_two hsum1]
  intro heq
  have hdiff := add_left_cancel (mul_left_cancel₀ (by norm_num : (1 / 2 : ℂ) ≠ 0) heq)
  rw [weightedGenPrimeZeta_one, weightedGenPrimeZeta_one] at hdiff
  have h4 : (∑' p : Nat.Primes, (p : ℂ) ^ (-(2 * s))) * 4 =
      (∑' p : Nat.Primes, (p : ℂ) ^ (-(2 * s))) * 2 := by
    rw [← tsum_mul_right, ← tsum_mul_right, ← hdiff]
    exact tsum_congr fun p ↦ by norm_num [z]
  have hpz0 : ∑' p : Nat.Primes, (p : ℂ) ^ (-(2 * s)) ≠ 0 := by
    have hcongr : (fun p : Nat.Primes ↦ (p : ℂ) ^ (-(2 * s))) =
        fun p : Nat.Primes ↦ (((p : ℝ) ^ (-(4 : ℝ)) : ℝ) : ℂ) := funext fun p ↦ by
      rw [show (2 * s : ℂ) = ((4 : ℝ) : ℂ) by norm_num [s], ← Complex.ofReal_natCast,
        Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_neg]
    rw [hcongr, ← Complex.ofReal_tsum, ← Real.primeZeta_def]
    exact Complex.ofReal_ne_zero.mpr (Real.primeZeta_pos (by norm_num)).ne'
  exact absurd (mul_left_cancel₀ hpz0 h4) (by norm_num)

end Papers.arxiv_2412_05991

end
