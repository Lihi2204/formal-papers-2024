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

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Data.PNat.Prime
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Bosonic Fock Space $\ell^2(\mathbb{N}_+)$ and Prime-Site Arithmetic

Foundational Hilbert space `BosonFock = ℓ²(ℕ₊, ℂ)`, canonical number-state basis `ket`, prime
multiplicity `primeExp`, prime-divisor finsets `primeFactorFinset`, total particle count
`primeOmega`, and factorial weights `factWeight` (`arXiv:2412.05991v1`, Section 2.1).

## Source correspondence

Corresponds to `arXiv:2412.05991v1`, Subsection 2.1.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Complex Filter Finset
open scoped ComplexConjugate ENNReal InnerProductSpace NNReal Topology

namespace Papers.arxiv_2412_05991

/-- Bosonic Fock space $\ell^2(\mathbb{N}_+, \mathbb{C})$ of square-summable sequences indexed by
positive integers. -/
abbrev BosonFock : Type := lp (fun _ : ℕ+ ↦ ℂ) 2

/-- Canonical Fock basis vector $|k\rangle \in \ell^2(\mathbb{N}_+, \mathbb{C})$ supported at
$k \in \mathbb{N}_+$. -/
def ket (k : ℕ+) : BosonFock := lp.single 2 k (1 : ℂ)

@[simp]
theorem ket_apply (k j : ℕ+) : ket k j = if j = k then 1 else 0 := by
  rw [ket, lp.single_apply]; split_ifs with h <;> simp [h]

@[simp]
theorem norm_ket (k : ℕ+) : ‖ket k‖ = 1 := by
  rw [ket, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), norm_one]

@[simp]
theorem inner_ket_ket (j k : ℕ+) : ⟪ket j, ket k⟫_ℂ = if j = k then 1 else 0 := by
  rw [ket, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one, ket_apply]

/-- Inner product with `ket k` on the left extracts the $k$-th coordinate. -/
theorem inner_ket_left (k : ℕ+) (v : BosonFock) : ⟪ket k, v⟫_ℂ = v k := by
  rw [ket, lp.inner_single_left, RCLike.inner_apply, map_one, mul_one]

/-- Inner product with `ket k` on the right extracts the conjugate $k$-th coordinate. -/
theorem inner_ket_right (k : ℕ+) (v : BosonFock) : ⟪v, ket k⟫_ℂ = star (v k) := by
  rw [ket, lp.inner_single_right, RCLike.inner_apply, one_mul, starRingEnd_apply]

/-- Orthonormality of the canonical basis `{ket k | k : ℕ+}`. -/
theorem orthonormal_ket : Orthonormal ℂ ket := by
  rw [orthonormal_iff_ite]; exact inner_ket_ket

/-- Canonical Hilbert basis of `BosonFock` given by `{ket k | k : ℕ+}`. -/
noncomputable def hilbertBasisKet : HilbertBasis ℕ+ ℂ BosonFock :=
  HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ BosonFock)

@[simp]
theorem hilbertBasisKet_apply (k : ℕ+) : hilbertBasisKet k = ket k :=
  hilbertBasisKet.repr.injective (hilbertBasisKet.repr_self k)

@[simp]
theorem hilbertBasisKet_repr_apply (v : BosonFock) (k : ℕ+) :
    hilbertBasisKet.repr v k = v k := rfl

/-- Unconditional Hilbert-basis expansion $v = \sum_{k \in \mathbb{N}_+} v_k |k\rangle$. -/
theorem hasSum_ket_repr (v : BosonFock) : HasSum (fun k : ℕ+ ↦ v k • ket k) v := by
  simpa using hilbertBasisKet.hasSum_repr v

/-- Square-summability of coordinate norms for any $\ell^2$ sequence. -/
theorem summable_lp_norm_sq {ι : Type*} (v : lp (fun _ : ι ↦ ℂ) 2) :
    Summable (fun i : ι ↦ ‖v i‖ ^ 2) := by
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using
    (lp.memℓp v).summable (by norm_num : 0 < (2 : ℝ≥0∞).toReal)

/-- Computable divisibility decision on `ℕ+`. -/
scoped instance instDecidableDvdPNat (n k : ℕ+) : Decidable (n ∣ k) :=
  decidable_of_iff ((n : ℕ) ∣ (k : ℕ)) PNat.dvd_iff.symm

/-- Prime multiplicity $a_p(k)$ of a prime $p$ in the factorization of $k \in \mathbb{N}_+$. -/
def primeExp (p : Nat.Primes) (k : ℕ+) : ℕ := (k : ℕ).factorization p

@[simp]
theorem primeExp_one (p : Nat.Primes) : primeExp p 1 = 0 := by simp [primeExp]

@[simp]
theorem primeExp_prime (p q : Nat.Primes) :
    primeExp p (q : ℕ+) = if p = q then 1 else 0 := by
  rw [primeExp, Nat.Primes.coe_pnat_nat, q.property.factorization, Finsupp.single_apply]
  split_ifs with h1 h2 h2
  · rfl
  · exact False.elim (h2 (Subtype.ext h1.symm))
  · exact False.elim (h1 (congrArg Subtype.val h2.symm))
  · rfl

/-- Additivity of `primeExp p` under multiplication: $a_p(mn) = a_p(m) + a_p(n)$. -/
theorem primeExp_mul (p : Nat.Primes) (m n : ℕ+) :
    primeExp p (m * n) = primeExp p m + primeExp p n := by
  simp [primeExp, Nat.factorization_mul m.ne_zero n.ne_zero]

/-- Power rule for `primeExp p`: $a_p(k^n) = n \cdot a_p(k)$. -/
theorem primeExp_pow (p : Nat.Primes) (k : ℕ+) (n : ℕ) :
    primeExp p (k ^ n) = n * primeExp p k := by
  simp [primeExp, Nat.factorization_pow]

@[simp]
theorem primeExp_prime_pow (p q : Nat.Primes) (n : ℕ) :
    primeExp p ((q : ℕ+) ^ n) = if p = q then n else 0 := by
  rw [primeExp_pow, primeExp_prime]; split_ifs <;> simp

/-- If $p \nmid k$, then $a_p(k) = 0$. -/
theorem primeExp_eq_zero_of_not_dvd {p : Nat.Primes} {k : ℕ+} (h : ¬ (p : ℕ+) ∣ k) :
    primeExp p k = 0 := by
  rw [PNat.dvd_iff, Nat.Primes.coe_pnat_nat] at h
  exact Nat.factorization_eq_zero_of_not_dvd h

/-- If $p \mid k$, then $0 < a_p(k)$. -/
theorem primeExp_pos_of_dvd {p : Nat.Primes} {k : ℕ+} (h : (p : ℕ+) ∣ k) :
    0 < primeExp p k := by
  rw [PNat.dvd_iff, Nat.Primes.coe_pnat_nat] at h
  exact p.property.factorization_pos_of_dvd k.ne_zero h

/-- Finite set of prime divisors of $k \in \mathbb{N}_+$ in `Nat.Primes`. -/
def primeFactorFinset (k : ℕ+) : Finset Nat.Primes :=
  (k : ℕ).primeFactors.attach.map
    ({ toFun := fun p : ↥(k : ℕ).primeFactors ↦ ⟨p.1, Nat.prime_of_mem_primeFactors p.2⟩
       inj' := fun _ _ h ↦ Subtype.ext (congrArg (fun x : Nat.Primes ↦ (x : ℕ)) h) } :
      ↥(k : ℕ).primeFactors ↪ Nat.Primes)

@[simp]
theorem mem_primeFactorFinset_iff {p : Nat.Primes} {k : ℕ+} :
    p ∈ primeFactorFinset k ↔ (p : ℕ+) ∣ k := by
  rw [primeFactorFinset, Finset.mem_map]
  constructor
  · rintro ⟨⟨q, hq⟩, _, hqp⟩
    rw [PNat.dvd_iff, Nat.Primes.coe_pnat_nat]
    exact (congrArg (fun x : Nat.Primes ↦ (x : ℕ)) hqp) ▸ (Nat.mem_primeFactors.mp hq).2.1
  · intro hdvd
    rw [PNat.dvd_iff, Nat.Primes.coe_pnat_nat] at hdvd
    exact ⟨⟨p, Nat.mem_primeFactors.mpr ⟨p.property, hdvd, k.ne_zero⟩⟩,
      Finset.mem_attach _ _, Subtype.ext rfl⟩

/-- Prime-power reconstruction $k = \prod_{p \mid k} p^{a_p(k)}$. -/
theorem prod_primeExp_eq_self (k : ℕ+) :
    (∏ p ∈ primeFactorFinset k, (p : ℕ+) ^ primeExp p k) = k := by
  apply PNat.eq
  rw [PNat.coe_coeMonoidHom.symm, map_prod]
  have hsub :
      (∏ x ∈ primeFactorFinset k, PNat.coeMonoidHom ((x : ℕ+) ^ primeExp x k)) =
        ∏ x ∈ (k : ℕ).primeFactors, x ^ (k : ℕ).factorization x := by
    rw [primeFactorFinset, Finset.prod_map]
    exact Finset.prod_attach (k : ℕ).primeFactors (fun p ↦ p ^ (k : ℕ).factorization p)
  rw [hsub]
  have hne : (∏ x ∈ (k : ℕ).primeFactors, x ^ (k : ℕ).factorization x) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  exact Nat.factorization_inj hne k.ne_zero
    (Nat.factorization_prod_pow_eq_self
      (fun p hp ↦ Nat.prime_of_mem_primeFactors (Nat.support_factorization (k : ℕ) ▸ hp)))

/-- Prime-power reconstruction over any finite set of primes containing all prime factors of $k$.
-/
theorem prod_primeExp_eq_self_of_subset {k : ℕ+} {S : Finset Nat.Primes}
    (hS : primeFactorFinset k ⊆ S) :
    (∏ p ∈ S, (p : ℕ+) ^ primeExp p k) = k := by
  rw [← Finset.prod_subset hS (fun p _ hp ↦ ?_), prod_primeExp_eq_self]
  rw [primeExp_eq_zero_of_not_dvd (mem_primeFactorFinset_iff.not.mp hp), pow_zero]

/-- Big prime-omega function $\Omega(k) = \sum_p a_p(k)$ counting prime factors with multiplicity.
-/
def primeOmega (k : ℕ+) : ℕ := ArithmeticFunction.cardFactors (k : ℕ)

@[simp]
theorem primeOmega_one : primeOmega 1 = 0 := by simp [primeOmega]

@[simp]
theorem primeOmega_prime (p : Nat.Primes) : primeOmega (p : ℕ+) = 1 := by
  rw [primeOmega, Nat.Primes.coe_pnat_nat, ArithmeticFunction.cardFactors_apply_prime p.property]

/-- Additivity of $\Omega$: $\Omega(mn) = \Omega(m) + \Omega(n)$. -/
theorem primeOmega_mul (m n : ℕ+) : primeOmega (m * n) = primeOmega m + primeOmega n := by
  simp [primeOmega, ArithmeticFunction.cardFactors_mul m.ne_zero n.ne_zero]

/-- Power rule for $\Omega$: $\Omega(k^n) = n \cdot \Omega(k)$. -/
theorem primeOmega_pow (k : ℕ+) (n : ℕ) : primeOmega (k ^ n) = n * primeOmega k := by
  simp [primeOmega, ArithmeticFunction.cardFactors_pow]

/-- Expansion $\Omega(k) = \sum_{p \mid k} a_p(k)$. -/
theorem primeOmega_eq_sum_primeExp (k : ℕ+) :
    primeOmega k = ∑ p ∈ primeFactorFinset k, primeExp p k := by
  rw [primeOmega, ArithmeticFunction.cardFactors_eq_sum_factorization, Finsupp.sum,
    Nat.support_factorization, primeFactorFinset, Finset.sum_map]
  exact (Finset.sum_attach (k : ℕ).primeFactors (fun p ↦ (k : ℕ).factorization p)).symm

/-- Expansion $\Omega(k) = \sum_{p \in S} a_p(k)$ for any finite set of primes $S$ containing all
prime factors of $k$. -/
theorem primeOmega_eq_sum_primeExp_of_subset {k : ℕ+} {S : Finset Nat.Primes}
    (hS : primeFactorFinset k ⊆ S) :
    primeOmega k = ∑ p ∈ S, primeExp p k := by
  rw [← Finset.sum_subset hS (fun p _ hp ↦ ?_), primeOmega_eq_sum_primeExp]
  exact primeExp_eq_zero_of_not_dvd (mem_primeFactorFinset_iff.not.mp hp)

/-- Site multiplicity is bounded above by total particle count: $a_p(k) \le \Omega(k)$. -/
theorem primeExp_le_primeOmega (p : Nat.Primes) (k : ℕ+) : primeExp p k ≤ primeOmega k := by
  by_cases hp : (p : ℕ+) ∣ k
  · rw [primeOmega_eq_sum_primeExp]
    exact Finset.single_le_sum (f := fun q ↦ primeExp q k) (fun _ _ ↦ Nat.zero_le _)
      (mem_primeFactorFinset_iff.mpr hp)
  · rw [primeExp_eq_zero_of_not_dvd hp]; exact Nat.zero_le _

@[simp]
theorem primeOmega_eq_zero_iff (k : ℕ+) : primeOmega k = 0 ↔ k = 1 := by
  rw [primeOmega, ArithmeticFunction.cardFactors_eq_zero_iff_eq_zero_or_one]; simp [k.ne_zero]

/-- $\Omega(k) = 1$ if and only if $k$ is prime. -/
theorem primeOmega_eq_one_iff (k : ℕ+) : primeOmega k = 1 ↔ (k : ℕ).Prime := by
  rw [primeOmega, ArithmeticFunction.cardFactors_eq_one_iff_prime]

/-- $\Omega(k) = 1$ if and only if $k$ equals some $p \in \mathrm{Primes}$. -/
theorem primeOmega_eq_one_iff_exists_prime (k : ℕ+) :
    primeOmega k = 1 ↔ ∃ p : Nat.Primes, k = (p : ℕ+) := by
  rw [primeOmega_eq_one_iff]
  exact ⟨fun hk ↦ ⟨⟨k, hk⟩, Subtype.ext rfl⟩, fun ⟨p, hp⟩ ↦ hp ▸ p.property⟩

/-- Factorial weight $x_k = \sqrt{\prod_p a_p(k)!}$ for $k \in \mathbb{N}_+$. -/
noncomputable def factWeight (k : ℕ+) : ℝ :=
  Real.sqrt (∏ p ∈ primeFactorFinset k, ((primeExp p k).factorial : ℝ))

/-- Representation of `factWeight k` over any finite set of primes containing all prime factors
of $k$. -/
theorem factWeight_eq_sqrt_prod_of_subset {k : ℕ+} {S : Finset Nat.Primes}
    (hS : primeFactorFinset k ⊆ S) :
    factWeight k = Real.sqrt (∏ p ∈ S, ((primeExp p k).factorial : ℝ)) := by
  rw [factWeight]
  congr 1
  refine Finset.prod_subset (f := fun p : Nat.Primes ↦ ((primeExp p k).factorial : ℝ))
    hS (fun p _ hp ↦ ?_)
  simp [primeExp_eq_zero_of_not_dvd (mem_primeFactorFinset_iff.not.mp hp)]

/-- Strict positivity $0 < x_k$ for every $k \in \mathbb{N}_+$. -/
theorem factWeight_pos (k : ℕ+) : 0 < factWeight k := by
  rw [factWeight]
  exact Real.sqrt_pos.mpr
    (Finset.prod_pos (f := fun p ↦ ((primeExp p k).factorial : ℝ))
      fun _ _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _))

/-- Non-vanishing $x_k \ne 0$ for every $k \in \mathbb{N}_+$. -/
theorem factWeight_ne_zero (k : ℕ+) : factWeight k ≠ 0 := (factWeight_pos k).ne'

@[simp]
theorem factWeight_one : factWeight 1 = 1 := by
  have hS : primeFactorFinset 1 ⊆ (∅ : Finset Nat.Primes) := fun p hp ↦ by
    rw [mem_primeFactorFinset_iff, PNat.dvd_one_iff] at hp
    exact False.elim (p.property.ne_one (congrArg PNat.val hp))
  rw [factWeight_eq_sqrt_prod_of_subset hS]; simp

@[simp]
theorem factWeight_prime (p : Nat.Primes) : factWeight (p : ℕ+) = 1 := by
  have hS : primeFactorFinset (p : ℕ+) ⊆ ({p} : Finset Nat.Primes) := fun q hq ↦ by
    rw [mem_primeFactorFinset_iff, PNat.dvd_iff, Nat.Primes.coe_pnat_nat,
      Nat.Primes.coe_pnat_nat] at hq
    rcases p.property.eq_one_or_self_of_dvd q hq with h1 | hpq
    · exact False.elim (q.property.ne_one h1)
    · exact Finset.mem_singleton.mpr (Subtype.ext hpq)
  rw [factWeight_eq_sqrt_prod_of_subset hS]; simp

@[simp]
theorem factWeight_prime_pow (p : Nat.Primes) (n : ℕ) :
    factWeight ((p : ℕ+) ^ n) = Real.sqrt (n.factorial : ℝ) := by
  have hS : primeFactorFinset ((p : ℕ+) ^ n) ⊆ ({p} : Finset Nat.Primes) := fun q hq ↦ by
    rw [mem_primeFactorFinset_iff, PNat.dvd_iff, PNat.pow_coe, Nat.Primes.coe_pnat_nat,
      Nat.Primes.coe_pnat_nat] at hq
    rcases p.property.eq_one_or_self_of_dvd q (q.property.dvd_of_dvd_pow hq) with h1 | hpq
    · exact False.elim (q.property.ne_one h1)
    · exact Finset.mem_singleton.mpr (Subtype.ext hpq)
  rw [factWeight_eq_sqrt_prod_of_subset hS]; simp

/-- Multiplicativity of $x_k$ on coprime positive integers: $x_{mn} = x_m x_n$ whenever
$\gcd(m, n) = 1$. -/
theorem factWeight_mul_of_coprime {m n : ℕ+} (h : Nat.Coprime m n) :
    factWeight (m * n) = factWeight m * factWeight n := by
  let S : Finset Nat.Primes := primeFactorFinset m ∪ primeFactorFinset n
  have hmn : primeFactorFinset (m * n) ⊆ S := fun p hp ↦ by
    rw [mem_primeFactorFinset_iff, PNat.dvd_iff, PNat.mul_coe, Nat.Primes.coe_pnat_nat] at hp
    rcases p.property.dvd_mul.mp hp with hpm | hpn
    · exact Finset.subset_union_left (mem_primeFactorFinset_iff.mpr (PNat.dvd_iff.mpr hpm))
    · exact Finset.subset_union_right (mem_primeFactorFinset_iff.mpr (PNat.dvd_iff.mpr hpn))
  rw [factWeight_eq_sqrt_prod_of_subset hmn,
    factWeight_eq_sqrt_prod_of_subset Finset.subset_union_left,
    factWeight_eq_sqrt_prod_of_subset Finset.subset_union_right,
    ← Real.sqrt_mul (Finset.prod_nonneg (f := fun p ↦ ((primeExp p m).factorial : ℝ))
      fun _ _ ↦ Nat.cast_nonneg _),
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [primeExp_mul]
  by_cases hpm : (p : ℕ+) ∣ m
  · have hpn : ¬ (p : ℕ+) ∣ n := fun hpn ↦ by
      rw [PNat.dvd_iff, Nat.Primes.coe_pnat_nat] at hpm hpn
      exact p.property.not_dvd_one (h ▸ Nat.dvd_gcd hpm hpn)
    simp [primeExp_eq_zero_of_not_dvd hpn]
  · simp [primeExp_eq_zero_of_not_dvd hpm]

@[simp]
theorem factWeight_sq (k : ℕ+) :
    factWeight k ^ 2 = ∏ p ∈ primeFactorFinset k, ((primeExp p k).factorial : ℝ) := by
  rw [factWeight]
  exact Real.sq_sqrt (Finset.prod_nonneg (f := fun p ↦ ((primeExp p k).factorial : ℝ))
    fun _ _ ↦ Nat.cast_nonneg _)

/-- Recurrence $x_{pk} = \sqrt{a_p(k) + 1}\, x_k$ for prime $p$ and $k \in \mathbb{N}_+$. -/
theorem factWeight_mul_prime (p : Nat.Primes) (k : ℕ+) :
    factWeight ((p : ℕ+) * k) = Real.sqrt ((primeExp p k + 1 : ℕ) : ℝ) * factWeight k := by
  let S : Finset Nat.Primes := insert p (primeFactorFinset k)
  have hpk : primeFactorFinset ((p : ℕ+) * k) ⊆ S := fun q hq ↦ by
    rw [mem_primeFactorFinset_iff, PNat.dvd_iff, PNat.mul_coe, Nat.Primes.coe_pnat_nat] at hq
    rcases q.property.dvd_mul.mp hq with hqp | hqk
    · rcases p.property.eq_one_or_self_of_dvd q hqp with h1 | hEq
      · exact False.elim (q.property.ne_one h1)
      · exact Subtype.ext hEq ▸ Finset.mem_insert_self p _
    · exact Finset.subset_insert p _
        (mem_primeFactorFinset_iff.mpr (PNat.dvd_iff.mpr hqk))
  rw [factWeight_eq_sqrt_prod_of_subset hpk,
    factWeight_eq_sqrt_prod_of_subset (Finset.subset_insert p _),
    ← Real.sqrt_mul (Nat.cast_nonneg _)]
  congr 1
  have hpS : p ∈ S := Finset.mem_insert_self p _
  rw [← Finset.mul_prod_erase S (fun q ↦ ((primeExp q ((p : ℕ+) * k)).factorial : ℝ)) hpS,
    ← Finset.mul_prod_erase S (fun q ↦ ((primeExp q k).factorial : ℝ)) hpS]
  have hhead : ((primeExp p ((p : ℕ+) * k)).factorial : ℝ) =
      ((primeExp p k + 1 : ℕ) : ℝ) * ((primeExp p k).factorial : ℝ) := by
    rw [primeExp_mul, primeExp_prime, ite_eq_left rfl, Nat.add_comm 1 (primeExp p k),
      Nat.factorial_succ, Nat.cast_mul]
  rw [hhead, mul_assoc]
  congr 2
  refine Finset.prod_congr rfl fun q hq ↦ ?_
  rw [primeExp_mul, primeExp_prime, ite_eq_right (Finset.mem_erase.mp hq).1, zero_add]

/-- Division recurrence $x_k = \sqrt{a_p(k)}\, x_{k/p}$ whenever $p \mid k$. -/
theorem factWeight_div_prime {p : Nat.Primes} {k : ℕ+} (h : (p : ℕ+) ∣ k) :
    factWeight k = Real.sqrt (primeExp p k : ℝ) * factWeight (PNat.divExact k p) := by
  have hk : (p : ℕ+) * PNat.divExact k p = k := PNat.mul_div_exact h
  generalize PNat.divExact k p = m at hk ⊢; subst k
  rw [factWeight_mul_prime, primeExp_mul, primeExp_prime, ite_eq_left rfl, add_comm]

end Papers.arxiv_2412_05991

end
