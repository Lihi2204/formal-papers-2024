module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sartaj Ul Hasan, Ramandeep Kaur, "Some new
   classes of permutation polynomials and their compositional inverses", arXiv:2407.12688,
   https://arxiv.org/abs/2407.12688, DOI: https://doi.org/10.1016/j.ffa.2025.102685. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.FieldTheory.Finite.SubfieldLattice
public import PaperLib.FieldTheory.PermutationPolynomial.LocalMethod
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

import Mathlib.FieldTheory.Finite.Trace

/-!
# Preliminaries for Permutation Polynomials of the Form $L(X) + \mathrm{Tr}_m^{3m}(X)^s$

This module formalizes Section 2 (Definitions 2.1–2.5 and Lemma 2.6) of Sartaj Ul Hasan and
Ramandeep Kaur, *Some new classes of permutation polynomials and their compositional inverses*
(`arXiv:2407.12688`, `main.tex`):

1. **Relative trace polynomials and base subfields (`relTracePoly`, `baseField`)**: over any
   semiring $R$, the relative trace polynomial
   $\mathrm{Tr}_m^n(X) = \sum_{i = 0}^{(n - m) / m} X^{p^{m i}}$, its evaluation, `Finset.range`
   and cubic ($n = 3m$) expansions, $(p^m)$- and $p$-linearized structure, and identification on
   `GaloisField p n` with `Algebra.trace` down to the Frobenius-fixed intermediate field
   $\mathbb{F}_{p^m} = \mathrm{baseField}\,p\,m\,n \subseteq \mathbb{F}_{p^n}$.
2. **Preliminary bridges (`isQLinearized_sum_range`, `pow_padicValInt_dvd_and_not_succ_dvd`,
   `legendreSym_trichotomy`, `exists_legendreSym_eq_neg_one`)**: $q$-linearized sums, exact
   prime-power divisibility for `padicValInt` on nonzero integers, and the $\{1, -1, 0\}$ residue
   trichotomy of `legendreSym`.
3. **Unit circles and cubic unit-circle arithmetic (`unitCircle`)**: the $d$-th unit circle
   $\mu_d = \{x \mid x^d = 1\}$ over monoids, fields, and `AlgebraicClosure`, together with the
   exact cardinality $|\mu_{q^2 + q + 1}| = q^2 + q + 1$ in $\mathbb{F}_{q^3}$ ($q = p^m$),
   existence of elements $a \in \mu_{q^2 + q + 1} \setminus \{1\}$, and Frobenius/inversion
   identities ($a^{q^3} = a$, $a^{-1} = a^{q + q^2}$, $a^{1 + q^2} = (a^q)^{-1}$, and fixed-point
   characterizations).
4. **Wu–Yuan criterion on `GaloisField p (n * m)`
   (`isPermutation_localMethodPoly_galoisField_iff`)**: specialization of Wu–Yuan's local-method
   criterion to `GaloisField p (n * m)` over `baseField p m (n * m)`.

## Main declarations

* `Papers.arxiv_2407_12688.relTracePoly`, `Papers.arxiv_2407_12688.relTracePoly_eq_sum_range`,
  `Papers.arxiv_2407_12688.relTracePoly_three_mul`,
  `Papers.arxiv_2407_12688.isQLinearized_relTracePoly`, `Papers.arxiv_2407_12688.baseField`,
  `Papers.arxiv_2407_12688.natCard_baseField`, `Papers.arxiv_2407_12688.finrank_baseField`,
  `Papers.arxiv_2407_12688.eval_relTracePoly_eq_algebraTrace`.
* `Papers.arxiv_2407_12688.isQLinearized_sum_range`,
  `Papers.arxiv_2407_12688.pow_padicValInt_dvd_and_not_succ_dvd`,
  `Papers.arxiv_2407_12688.legendreSym_trichotomy`,
  `Papers.arxiv_2407_12688.exists_legendreSym_eq_neg_one`.
* `Papers.arxiv_2407_12688.unitCircle`,
  `Papers.arxiv_2407_12688.mem_unitCircle_algebraicClosure_iff`,
  `Papers.arxiv_2407_12688.natCard_cubicUnitCircle`,
  `Papers.arxiv_2407_12688.exists_mem_cubicUnitCircle_ne_one`,
  `Papers.arxiv_2407_12688.pow_cube_eq_self`, `Papers.arxiv_2407_12688.inv_eq_pow_add_sq`,
  `Papers.arxiv_2407_12688.pow_one_add_sq_eq_inv_pow`.
* `Papers.arxiv_2407_12688.isPermutation_localMethodPoly_galoisField_iff`.

## Source correspondence

* `main.tex`:
  * Definition 2.1 (relative trace $\mathrm{Tr}_m^n$): `relTracePoly`, `relTracePoly_def`,
    `eval_relTracePoly`, `relTracePoly_eq_sum_range`, `relTracePoly_three_mul`,
    `isQLinearized_relTracePoly`, `baseField`, `natCard_baseField`, `finrank_baseField`,
    `finrank_baseField_three_mul`, `eval_relTracePoly_eq_algebraTrace`.
  * Definition 2.2 ($q$-linearized polynomials): `isQLinearized_sum_range`,
    `isQLinearized_of_isQLinearized_pow`.
  * Definition 2.3 ($p$-adic valuation $\nu_p(a)$): `pow_padicValInt_dvd_and_not_succ_dvd`.
  * Definition 2.4 (Legendre symbol $\eta(c)$): `legendreSym_trichotomy`,
    `exists_legendreSym_eq_neg_one`.
  * Definition 2.5 (unit circle $\mu_d$): `unitCircle`, `unitCircle_def`, `mem_unitCircle`,
    `map_mem_unitCircle_iff`, `algebraMap_mem_unitCircle_iff`,
    `mem_unitCircle_algebraicClosure_iff`, `natCard_cubicUnitCircle`,
    `exists_mem_cubicUnitCircle_ne_one`.
  * Lemma 2.6: `isPermutation_localMethodPoly_galoisField_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2407_12688

open Finset Polynomial

/-! ### 1. Relative Trace Polynomial and Base Subfield -/

section RelTracePoly

/-- The relative trace polynomial $\mathrm{Tr}_m^n(X) = \sum_{i = 0}^{(n - m) / m} X^{p^{m i}}$
over a semiring $R$. -/
noncomputable def relTracePoly (R : Type*) [Semiring R] (p m n : ℕ) : R[X] :=
  ∑ i ∈ Finset.Icc 0 ((n - m) / m), X ^ (p ^ (m * i))

/-- Definitional unfolding of `relTracePoly`. -/
theorem relTracePoly_def (R : Type*) [Semiring R] (p m n : ℕ) :
    relTracePoly R p m n = ∑ i ∈ Finset.Icc 0 ((n - m) / m), X ^ (p ^ (m * i)) := by
  rfl

/-- Evaluating `relTracePoly R p m n` at $x \in R$. -/
@[simp, grind =]
theorem eval_relTracePoly {R : Type*} [Semiring R] (p m n : ℕ) (x : R) :
    (relTracePoly R p m n).eval x = ∑ i ∈ Finset.Icc 0 ((n - m) / m), x ^ (p ^ (m * i)) := by
  rw [relTracePoly_def]
  classical
  induction Finset.Icc 0 ((n - m) / m) using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih =>
    rw [Finset.sum_insert hnot, Finset.sum_insert hnot, eval_add, eval_X_pow, ih]

/-- When $0 < m$, $0 < n$, and $m \mid n$, `relTracePoly R p m n` equals
$\sum_{i = 0}^{n / m - 1} X^{p^{m i}}$. -/
theorem relTracePoly_eq_sum_range (R : Type*) [Semiring R] (p : ℕ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hdvd : m ∣ n) :
    relTracePoly R p m n = ∑ i ∈ Finset.range (n / m), X ^ (p ^ (m * i)) := by
  have hmn : m ≤ n := Nat.le_of_dvd hn hdvd
  have hdiv : (n - m) / m + 1 = n / m := by
    rw [← Nat.add_div_right (n - m) hm, Nat.sub_add_cancel hmn]
  have hIcc : Finset.Icc 0 ((n - m) / m) = Finset.range (n / m) := by
    rw [← hdiv]
    ext i
    simp
  rw [relTracePoly_def, hIcc]

/-- Over a commutative ring $R$, when $0 < m$, $0 < n$, and $m \mid n$, `relTracePoly R p m n`
coincides with Wu–Yuan's untwisted trace polynomial `FiniteField.localTracePoly (p ^ m) (n / m) 1`.
-/
theorem relTracePoly_eq_localTracePoly_one (R : Type*) [CommRing R] (p : ℕ) {m n : ℕ}
    (hm : 0 < m) (hn : 0 < n) (hdvd : m ∣ n) :
    relTracePoly R p m n = FiniteField.localTracePoly (p ^ m) (n / m) 1 := by
  rw [relTracePoly_eq_sum_range R p hm hn hdvd, FiniteField.localTracePoly_one_eq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← pow_mul]

/-- Over a commutative ring $R$ with $0 < m$, `relTracePoly R p m (3 * m)` coincides with
`FiniteField.localTracePoly (p ^ m) 3 1`. -/
theorem relTracePoly_three_mul_eq_localTracePoly_one (R : Type*) [CommRing R] (p : ℕ) {m : ℕ}
    (hm : 0 < m) :
    relTracePoly R p m (3 * m) = FiniteField.localTracePoly (p ^ m) 3 1 := by
  rw [relTracePoly_eq_localTracePoly_one R p hm (by positivity) (dvd_mul_left m 3),
    Nat.mul_div_cancel 3 hm]

/-- Explicit cubic expansion of `relTracePoly` at $n = 3m$ ($0 < m$):
$\mathrm{Tr}_m^{3m}(X) = X + X^{p^m} + X^{(p^m)^2}$. -/
theorem relTracePoly_three_mul (R : Type*) [Semiring R] (p : ℕ) {m : ℕ} (hm : 0 < m) :
    relTracePoly R p m (3 * m) = X + X ^ (p ^ m) + X ^ ((p ^ m) ^ 2) := by
  rw [relTracePoly_eq_sum_range R p hm (by positivity) (dvd_mul_left m 3),
    Nat.mul_div_cancel 3 hm, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  simp [pow_mul]

/-- Every $(q^m)$-linearized polynomial over a semiring $R$ is also $q$-linearized. -/
theorem isQLinearized_of_isQLinearized_pow {R : Type*} [Semiring R] {q m : ℕ} {P : R[X]}
    (hP : P.IsQLinearized (q ^ m)) : P.IsQLinearized q := by
  rw [Polynomial.isQLinearized_iff] at hP ⊢
  intro d hd
  obtain ⟨i, rfl⟩ := hP d hd
  exact ⟨m * i, (pow_mul q m i).symm⟩

/-- Over any semiring $R$, `relTracePoly R p m n` is $(p^m)$-linearized. -/
theorem isQLinearized_relTracePoly (R : Type*) [Semiring R] (p m n : ℕ) :
    (relTracePoly R p m n).IsQLinearized (p ^ m) := by
  rw [relTracePoly_def, ← Polynomial.mem_qLinearizedSubmodule]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [Polynomial.mem_qLinearizedSubmodule, pow_mul]
  exact Polynomial.IsQLinearized.X_pow (p ^ m) i

/-- Over any semiring $R$, `relTracePoly R p m n` is $p$-linearized. -/
theorem isQLinearized_prime_relTracePoly (R : Type*) [Semiring R] (p m n : ℕ) :
    (relTracePoly R p m n).IsQLinearized p :=
  isQLinearized_of_isQLinearized_pow (isQLinearized_relTracePoly R p m n)

end RelTracePoly

section BaseField

/-- The intermediate field $\mathbb{F}_{p^m} = \{x \in \mathbb{F}_{p^n} \mid x^{p^m} = x\}$ inside
`GaloisField p n`, defined as the $m$-th Frobenius-power fixed field over `ZMod p`. -/
noncomputable def baseField (p m n : ℕ) [Fact p.Prime] :
    IntermediateField (ZMod p) (GaloisField p n) :=
  IntermediateField.frobeniusPow (ZMod p) (GaloisField p n) m

/-- Definitional unfolding of `baseField`. -/
theorem baseField_def (p m n : ℕ) [Fact p.Prime] :
    baseField p m n = IntermediateField.frobeniusPow (ZMod p) (GaloisField p n) m := by
  rfl

/-- Membership in `baseField p m n` holds if and only if $x^{p^m} = x$. -/
@[simp, grind =]
theorem mem_baseField_iff {p m n : ℕ} [Fact p.Prime] {x : GaloisField p n} :
    x ∈ baseField p m n ↔ x ^ (p ^ m) = x := by
  rw [baseField_def, IntermediateField.mem_frobeniusPow, Nat.card_zmod]

/-- When $0 < n$ and $m \mid n$, `baseField p m n` has cardinality $p^m$. -/
theorem natCard_baseField {p m n : ℕ} [Fact p.Prime] (hn : 0 < n) (hdvd : m ∣ n) :
    Nat.card (baseField p m n) = p ^ m := by
  have hfin : Module.finrank (ZMod p) (GaloisField p n) = n := GaloisField.finrank p hn.ne'
  rw [baseField_def, IntermediateField.natCard_frobeniusPow_of_dvd (hfin.symm ▸ hdvd),
    Nat.card_zmod]

/-- For $0 < m$, `baseField p m (3 * m)` has cardinality $p^m$. -/
theorem natCard_baseField_three_mul {p m : ℕ} [Fact p.Prime] (hm : 0 < m) :
    Nat.card (baseField p m (3 * m)) = p ^ m :=
  natCard_baseField (by positivity) (dvd_mul_left m 3)

/-- When $0 < m$, $0 < n$, and $m \mid n$, the extension degree of `GaloisField p n` over
`baseField p m n` equals $n / m$. -/
theorem finrank_baseField {p m n : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hn : 0 < n) (hdvd : m ∣ n) :
    Module.finrank (baseField p m n) (GaloisField p n) = n / m := by
  have htop : Module.finrank (ZMod p) (GaloisField p n) = n := GaloisField.finrank p hn.ne'
  have hsub : Module.finrank (ZMod p) (baseField p m n) = m := by
    rw [baseField_def, IntermediateField.finrank_frobeniusPow_of_dvd (htop.symm ▸ hdvd)]
  have hmul := Module.finrank_mul_finrank (ZMod p) (baseField p m n) (GaloisField p n)
  rw [hsub, htop] at hmul
  exact Nat.eq_of_mul_eq_mul_left hm (hmul.trans (Nat.mul_div_cancel' hdvd).symm)

/-- For $0 < m$, `GaloisField p (3 * m)` has degree $3$ over `baseField p m (3 * m)`. -/
@[simp]
theorem finrank_baseField_three_mul {p m : ℕ} [Fact p.Prime] (hm : 0 < m) :
    Module.finrank (baseField p m (3 * m)) (GaloisField p (3 * m)) = 3 := by
  rw [finrank_baseField hm (by positivity) (dvd_mul_left m 3), Nat.mul_div_cancel 3 hm]

/-- When $0 < m$, $0 < n$, and $m \mid n$, evaluating `relTracePoly` on `GaloisField p n` agrees
with the field-theoretic relative trace `Algebra.trace (baseField p m n) (GaloisField p n)`. -/
theorem eval_relTracePoly_eq_algebraTrace {p m n : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hn : 0 < n) (hdvd : m ∣ n) (x : GaloisField p n) :
    (relTracePoly (GaloisField p n) p m n).eval x =
      algebraMap (baseField p m n) (GaloisField p n)
        (Algebra.trace (baseField p m n) (GaloisField p n) x) := by
  rw [relTracePoly_eq_sum_range _ p hm hn hdvd, ← coe_evalRingHom, map_sum,
    FiniteField.algebraMap_trace_eq_sum_pow, finrank_baseField hm hn hdvd,
    natCard_baseField hn hdvd]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [coe_evalRingHom, eval_X_pow, pow_mul]

end BaseField

/-! ### 2. Linearized Sums, $p$-Adic Valuation, and Legendre Symbol -/

section PreliminaryBridges

/-- Over any semiring $R$, every polynomial of the form $\sum_{i = 0}^{n - 1} \alpha_i X^{q^i}$ is
$q$-linearized. -/
theorem isQLinearized_sum_range {R : Type*} [Semiring R] (q n : ℕ) (α : ℕ → R) :
    (∑ i ∈ Finset.range n, C (α i) * X ^ (q ^ i)).IsQLinearized q := by
  rw [← Polynomial.mem_qLinearizedSubmodule]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [Polynomial.mem_qLinearizedSubmodule]
  exact Polynomial.IsQLinearized.C_mul_X_pow q i (α i)

/-- For a prime $p$ and a nonzero integer $a \in \mathbb{Z}$, $p^{\nu_p(a)}$ divides $a$ while
$p^{\nu_p(a) + 1}$ does not divide $a$. -/
theorem pow_padicValInt_dvd_and_not_succ_dvd (p : ℕ) [Fact p.Prime] {a : ℤ} (ha : a ≠ 0) :
    (p : ℤ) ^ padicValInt p a ∣ a ∧ ¬ (p : ℤ) ^ (padicValInt p a + 1) ∣ a := by
  refine ⟨padicValInt_dvd a, fun h ↦ ?_⟩
  rcases (padicValInt_dvd_iff (padicValInt p a + 1) a).mp h with rfl | hle
  · exact ha rfl
  · omega

/-- Residue trichotomy of the Legendre symbol `legendreSym p c` for a prime $p$ and
$c \in \mathbb{Z}$: `legendreSym p c` equals $1$ iff $c \bmod p$ is a nonzero square, $-1$ iff
$c \bmod p$ is a nonsquare (hence nonzero), and $0$ iff $c \equiv 0 \pmod p$. -/
theorem legendreSym_trichotomy (p : ℕ) [Fact p.Prime] (c : ℤ) :
    (legendreSym p c = 1 ↔ IsSquare (c : ZMod p) ∧ (c : ZMod p) ≠ 0) ∧
      (legendreSym p c = -1 ↔ ¬ IsSquare (c : ZMod p) ∧ (c : ZMod p) ≠ 0) ∧
      (legendreSym p c = 0 ↔ (c : ZMod p) = 0) := by
  refine ⟨?_, ?_, legendreSym.eq_zero_iff p c⟩
  · constructor
    · intro h1
      have hc0 : (c : ZMod p) ≠ 0 := by
        intro hc0
        rw [(legendreSym.eq_zero_iff p c).mpr hc0] at h1
        omega
      exact ⟨(legendreSym.eq_one_iff p hc0).mp h1, hc0⟩
    · rintro ⟨hsq, hc0⟩
      exact (legendreSym.eq_one_iff p hc0).mpr hsq
  · rw [legendreSym.eq_neg_one_iff]
    exact ⟨fun hnsq ↦ ⟨hnsq, fun hc0 ↦ hnsq (hc0 ▸ IsSquare.zero)⟩, fun h ↦ h.1⟩

/-- Every odd prime $p$ admits an integer $c \in \mathbb{Z}$ whose Legendre symbol is $-1$. -/
theorem exists_legendreSym_eq_neg_one (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ c : ℤ, legendreSym p c = -1 := by
  have hchar : ringChar (ZMod p) ≠ 2 := by rwa [ZMod.ringChar_zmod_n]
  obtain ⟨x, hx⟩ := FiniteField.exists_nonsquare hchar
  refine ⟨x.val, ?_⟩
  rw [legendreSym.eq_neg_one_iff, Int.cast_natCast, ZMod.natCast_zmod_val]
  exact hx

end PreliminaryBridges

/-! ### 3. Unit Circle $\mu_d$ and Cubic Unit Circle $\mu_{q^2 + q + 1}$ -/

section UnitCircle

/-- The unit circle $\mu_d = \{x \in M \mid x^d = 1\}$ of exponent $d$ in a monoid $M$. -/
def unitCircle (M : Type*) [Monoid M] (d : ℕ) : Set M :=
  {x : M | x ^ d = 1}

/-- Definitional unfolding of `unitCircle`. -/
theorem unitCircle_def (M : Type*) [Monoid M] (d : ℕ) :
    unitCircle M d = {x : M | x ^ d = 1} := by
  rfl

/-- Membership in `unitCircle M d` holds if and only if $x^d = 1$. -/
@[simp, grind =]
theorem mem_unitCircle {M : Type*} [Monoid M] {d : ℕ} {x : M} :
    x ∈ unitCircle M d ↔ x ^ d = 1 := by
  rfl

/-- The identity element $1 \in M$ belongs to `unitCircle M d` for every $d$. -/
theorem one_mem_unitCircle {M : Type*} [Monoid M] (d : ℕ) : (1 : M) ∈ unitCircle M d := by
  simp

/-- In a commutative monoid, `unitCircle M d` is closed under multiplication. -/
theorem mul_mem_unitCircle {M : Type*} [CommMonoid M] {d : ℕ} {x y : M}
    (hx : x ∈ unitCircle M d) (hy : y ∈ unitCircle M d) :
    x * y ∈ unitCircle M d := by
  rw [mem_unitCircle] at hx hy ⊢
  rw [mul_pow, hx, hy, mul_one]

/-- In a division monoid, `unitCircle M d` is closed under inversion. -/
theorem inv_mem_unitCircle {M : Type*} [DivisionMonoid M] {d : ℕ} {x : M}
    (hx : x ∈ unitCircle M d) :
    x⁻¹ ∈ unitCircle M d := by
  rw [mem_unitCircle] at hx ⊢
  rw [inv_pow, hx, inv_one]

/-- In any monoid, `unitCircle M d` is closed under natural powers. -/
theorem pow_mem_unitCircle {M : Type*} [Monoid M] {d : ℕ} {x : M}
    (hx : x ∈ unitCircle M d) (k : ℕ) :
    x ^ k ∈ unitCircle M d := by
  rw [mem_unitCircle] at hx ⊢
  rw [← pow_mul, mul_comm, pow_mul, hx, one_pow]

/-- In a nontrivial monoid with zero and for $0 < d$, every element of `unitCircle M d` is nonzero.
-/
theorem ne_zero_of_mem_unitCircle {M : Type*} [MonoidWithZero M] [Nontrivial M] {d : ℕ}
    (hd : 0 < d) {x : M} (hx : x ∈ unitCircle M d) :
    x ≠ 0 := by
  rintro rfl
  rw [mem_unitCircle, zero_pow hd.ne'] at hx
  exact zero_ne_one hx

/-- Any injective monoid homomorphism reflects and preserves membership in `unitCircle`. -/
theorem map_mem_unitCircle_iff {M N F : Type*} [Monoid M] [Monoid N] [FunLike F M N]
    [MonoidHomClass F M N] {φ : F} (hφ : Function.Injective φ) {d : ℕ} {x : M} :
    φ x ∈ unitCircle N d ↔ x ∈ unitCircle M d := by
  rw [mem_unitCircle, mem_unitCircle, ← map_pow, ← map_one φ, hφ.eq_iff]

/-- Embedding along `algebraMap E K` between fields preserves and reflects membership in
`unitCircle`. -/
theorem algebraMap_mem_unitCircle_iff {E K : Type*} [Field E] [Field K] [Algebra E K]
    {d : ℕ} {x : E} :
    algebraMap E K x ∈ unitCircle K d ↔ x ∈ unitCircle E d :=
  map_mem_unitCircle_iff (algebraMap E K).injective

/-- Embedding a field $E$ into `AlgebraicClosure F` preserves and reflects membership in
`unitCircle` (bridging $\mu_d \subseteq \overline{\mathbb{F}}_q$ with its rational points in $E$).
-/
theorem mem_unitCircle_algebraicClosure_iff {F E : Type*} [Field F] [Field E]
    [Algebra E (AlgebraicClosure F)] {d : ℕ} {x : E} :
    algebraMap E (AlgebraicClosure F) x ∈ unitCircle (AlgebraicClosure F) d ↔
      x ∈ unitCircle E d :=
  algebraMap_mem_unitCircle_iff

end UnitCircle

section CubicUnitCircle

/-- Every element of the cubic unit circle `unitCircle M (q ^ 2 + q + 1)` over a nontrivial monoid
with zero is nonzero. -/
theorem ne_zero_of_mem_cubicUnitCircle {M : Type*} [MonoidWithZero M] [Nontrivial M] {q : ℕ}
    {a : M} (ha : a ∈ unitCircle M (q ^ 2 + q + 1)) :
    a ≠ 0 :=
  ne_zero_of_mem_unitCircle (by positivity) ha

/-- If $a \in \mu_{q^2 + q + 1}$ in a monoid $M$, then $a^{q^3} = a$. -/
theorem pow_cube_eq_self {M : Type*} [Monoid M] {q : ℕ} {a : M}
    (ha : a ∈ unitCircle M (q ^ 2 + q + 1)) :
    a ^ (q ^ 3) = a := by
  rw [mem_unitCircle] at ha
  rcases eq_or_ne q 0 with rfl | hq0
  · simpa using ha.symm
  · rcases Nat.exists_eq_succ_of_ne_zero hq0 with ⟨r, rfl⟩
    have hexp : (r + 1) ^ 3 = ((r + 1) ^ 2 + (r + 1) + 1) * r + 1 := by ring
    rw [hexp, pow_add, pow_mul, ha, one_pow, one_mul, pow_one]

/-- If $a \in \mu_{q^2 + q + 1}$ in a group with zero $G_0$, then $a^{-1} = a^{q + q^2}$. -/
theorem inv_eq_pow_add_sq {G₀ : Type*} [GroupWithZero G₀] {q : ℕ} {a : G₀}
    (ha : a ∈ unitCircle G₀ (q ^ 2 + q + 1)) :
    a⁻¹ = a ^ (q + q ^ 2) := by
  cases subsingleton_or_nontrivial G₀
  · exact Subsingleton.elim _ _
  · have ha0 : a ≠ 0 := ne_zero_of_mem_cubicUnitCircle ha
    have hmul : a * a ^ (q + q ^ 2) = 1 := by
      rw [← pow_succ', show q + q ^ 2 + 1 = q ^ 2 + q + 1 by ring]
      exact mem_unitCircle.mp ha
    calc
      a⁻¹ = a⁻¹ * (a * a ^ (q + q ^ 2)) := by rw [hmul, mul_one]
      _ = a ^ (q + q ^ 2) := by rw [← mul_assoc, inv_mul_cancel₀ ha0, one_mul]

/-- If $a \in \mu_{q^2 + q + 1}$ in a group with zero $G_0$, then $a^{1 + q^2} = (a^q)^{-1}$. -/
theorem pow_one_add_sq_eq_inv_pow {G₀ : Type*} [GroupWithZero G₀] {q : ℕ} {a : G₀}
    (ha : a ∈ unitCircle G₀ (q ^ 2 + q + 1)) :
    a ^ (1 + q ^ 2) = (a ^ q)⁻¹ := by
  cases subsingleton_or_nontrivial G₀
  · exact Subsingleton.elim _ _
  · have haq0 : a ^ q ≠ 0 := pow_ne_zero q (ne_zero_of_mem_cubicUnitCircle ha)
    have hmul : a ^ q * a ^ (1 + q ^ 2) = 1 := by
      rw [← pow_add, show q + (1 + q ^ 2) = q ^ 2 + q + 1 by ring]
      exact mem_unitCircle.mp ha
    calc
      a ^ (1 + q ^ 2) = (a ^ q)⁻¹ * (a ^ q * a ^ (1 + q ^ 2)) := by
        rw [← mul_assoc, inv_mul_cancel₀ haq0, one_mul]
      _ = (a ^ q)⁻¹ := by rw [hmul, mul_one]

/-- If $a \in \mu_{q^2 + q + 1}$, then $a^q \in \mu_{q^2 + q + 1}$. -/
theorem pow_q_mem_cubicUnitCircle {M : Type*} [Monoid M] {q : ℕ} {a : M}
    (ha : a ∈ unitCircle M (q ^ 2 + q + 1)) :
    a ^ q ∈ unitCircle M (q ^ 2 + q + 1) :=
  pow_mem_unitCircle ha q

/-- If $a \in \mu_{q^2 + q + 1}$, then $a^{q^2} \in \mu_{q^2 + q + 1}$. -/
theorem pow_sq_mem_cubicUnitCircle {M : Type*} [Monoid M] {q : ℕ} {a : M}
    (ha : a ∈ unitCircle M (q ^ 2 + q + 1)) :
    a ^ (q ^ 2) ∈ unitCircle M (q ^ 2 + q + 1) :=
  pow_mem_unitCircle ha (q ^ 2)

/-- For $a \in \mu_{q^2 + q + 1}$, $a^q = 1$ holds if and only if $a = 1$. -/
theorem pow_q_eq_one_iff {M : Type*} [Monoid M] {q : ℕ} {a : M}
    (ha : a ∈ unitCircle M (q ^ 2 + q + 1)) :
    a ^ q = 1 ↔ a = 1 := by
  refine ⟨fun hq ↦ ?_, fun h ↦ by rw [h, one_pow]⟩
  have hsq : a ^ (q ^ 2) = 1 := by rw [sq, pow_mul, hq, one_pow]
  have h1 := mem_unitCircle.mp ha
  rwa [pow_add, pow_add, hsq, hq, pow_one, one_mul, one_mul] at h1

/-- For $a \in \mu_{q^2 + q + 1}$, $a^{q^2} = 1$ holds if and only if $a = 1$. -/
theorem pow_sq_eq_one_iff {M : Type*} [Monoid M] {q : ℕ} {a : M}
    (ha : a ∈ unitCircle M (q ^ 2 + q + 1)) :
    a ^ (q ^ 2) = 1 ↔ a = 1 := by
  refine ⟨fun hsq ↦ ?_, fun h ↦ by rw [h, one_pow]⟩
  calc
    a = a ^ (q ^ 3) := (pow_cube_eq_self ha).symm
    _ = (a ^ (q ^ 2)) ^ q := by rw [← pow_mul, show q ^ 2 * q = q ^ 3 by ring]
    _ = 1 := by rw [hsq, one_pow]

/-- For $a \in \mu_{q^2 + q + 1}$, $a^{q + q^2} = 1$ holds if and only if $a = 1$. -/
theorem pow_add_sq_eq_one_iff {M : Type*} [Monoid M] {q : ℕ} {a : M}
    (ha : a ∈ unitCircle M (q ^ 2 + q + 1)) :
    a ^ (q + q ^ 2) = 1 ↔ a = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, one_pow]⟩
  have h1 := mem_unitCircle.mp ha
  rw [show q ^ 2 + q + 1 = (q + q ^ 2) + 1 by ring, pow_add, pow_one, h, one_mul] at h1
  exact h1

/-- For $a \in \mu_{q^2 + q + 1}$, $a^{1 + q^2} = 1$ holds if and only if $a = 1$. -/
theorem pow_one_add_sq_eq_one_iff {M : Type*} [Monoid M] {q : ℕ} {a : M}
    (ha : a ∈ unitCircle M (q ^ 2 + q + 1)) :
    a ^ (1 + q ^ 2) = 1 ↔ a = 1 := by
  refine ⟨fun h ↦ (pow_q_eq_one_iff ha).mp ?_, fun h ↦ by rw [h, one_pow]⟩
  have h1 := mem_unitCircle.mp ha
  rw [show q ^ 2 + q + 1 = (1 + q ^ 2) + q by ring, pow_add, h, one_mul] at h1
  exact h1

/-- Exact cardinality of the cubic unit circle $\mu_{q^2 + q + 1} \subseteq \mathbb{F}_{q^3}$
($q = p^m$, $0 < m$): $|\mu_{q^2 + q + 1}| = q^2 + q + 1$. -/
theorem natCard_cubicUnitCircle (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 0 < m) :
    Nat.card (unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)) =
      (p ^ m) ^ 2 + p ^ m + 1 := by
  let F := baseField p m (3 * m)
  let E := GaloisField p (3 * m)
  have hcardF : Nat.card F = p ^ m := natCard_baseField_three_mul hm
  have hfin : Module.finrank F E = 3 := finrank_baseField_three_mul hm
  have hcardE : Nat.card E = (p ^ m) ^ 3 := by
    rw [GaloisField.card p (3 * m) (by positivity), mul_comm 3 m, pow_mul]
  have hsum : ∑ i ∈ Finset.range (Module.finrank F E), Nat.card F ^ i =
      (p ^ m) ^ 2 + p ^ m + 1 := by
    rw [hfin, hcardF, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    ring
  have hnorm_iff : ∀ x : E, x ∈ unitCircle E ((p ^ m) ^ 2 + p ^ m + 1) ↔
      Algebra.norm F x = 1 := fun x ↦ by
    rw [mem_unitCircle, ← (algebraMap F E).injective.eq_iff, map_one,
      FiniteField.algebraMap_norm_eq_pow_sum, hsum]
  rw [Nat.card_congr (Equiv.subtypeEquivRight hnorm_iff),
    FiniteField.natCard_norm_fiber_of_ne_zero (one_ne_zero : (1 : F) ≠ 0), hcardE, hcardF]
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq : 2 ≤ p ^ m := le_trans (by simpa using hp) (Nat.pow_le_pow_right (by omega) hm)
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : p ^ m ≠ 0) with ⟨r, hr⟩
  have hmul : ((p ^ m) ^ 2 + p ^ m + 1) * (p ^ m - 1) = (p ^ m) ^ 3 - 1 := by
    rw [hr, Nat.succ_eq_add_one, Nat.add_sub_cancel]
    have hcube : (r + 1) ^ 3 = ((r + 1) ^ 2 + (r + 1) + 1) * r + 1 := by ring
    omega
  rw [← hmul, Nat.mul_div_cancel _ (by omega)]

/-- For every prime $p$ and $0 < m$, the cubic unit circle $\mu_{q^2 + q + 1}$ in
`GaloisField p (3 * m)` ($q = p^m$) contains an element $a \neq 1$. -/
theorem exists_mem_cubicUnitCircle_ne_one (p : ℕ) [Fact p.Prime] {m : ℕ} (hm : 0 < m) :
    ∃ a ∈ unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1), a ≠ 1 := by
  let S := unitCircle (GaloisField p (3 * m)) ((p ^ m) ^ 2 + p ^ m + 1)
  have hcard : Nat.card S = (p ^ m) ^ 2 + p ^ m + 1 := natCard_cubicUnitCircle p hm
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq : 2 ≤ p ^ m := le_trans (by simpa using hp) (Nat.pow_le_pow_right (by omega) hm)
  have hgt1 : 1 < Nat.card S := by
    rw [hcard]
    nlinarith
  have _ : Finite S := Subtype.finite
  have _ : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp hgt1
  obtain ⟨⟨a, ha⟩, hne⟩ := exists_ne (⟨1, one_mem_unitCircle _⟩ : S)
  exact ⟨a, ha, fun ha1 ↦ hne (Subtype.ext ha1)⟩

end CubicUnitCircle

/-! ### 4. Wu–Yuan Criterion on `GaloisField p (n * m)` -/

section WuYuanGaloisField

/-- **Wu–Yuan's local-method permutation criterion on `GaloisField p (n * m)`**: for $0 < m$,
$1 < n$, parameters $a_i \in \mu_{\sum_{k = 0}^{n - 1} q^k}$ ($q = p^m$), weights
$u_i \in \mathbb{F}_{q^n}$, and positive exponents $\mathrm{exps}_i > 0$,
`FiniteField.localMethodPoly (p ^ m) n a u exps` permutes `GaloisField p (n * m)` if and only if
$\gcd(\prod_i \mathrm{exps}_i, p^m - 1) = 1$ and $\det(D_1 D_2) \neq 0$. -/
theorem isPermutation_localMethodPoly_galoisField_iff {p m n : ℕ} [Fact p.Prime]
    (hm : 0 < m) (hn : 1 < n) {a u : Fin n → GaloisField p (n * m)} {exps : Fin n → ℕ}
    (ha : ∀ i : Fin n,
      a i ∈ unitCircle (GaloisField p (n * m)) (∑ k ∈ Finset.range n, (p ^ m) ^ k))
    (hexps : ∀ i : Fin n, 0 < exps i) :
    (FiniteField.localMethodPoly (p ^ m) n a u exps).IsPermutation ↔
      (∏ i : Fin n, exps i).Coprime (p ^ m - 1) ∧
        (FiniteField.localMethodD1 (p ^ m) n a u exps *
          FiniteField.localMethodD2 (p ^ m) n a).det ≠ 0 := by
  have hnm : 0 < n * m := Nat.mul_pos (zero_lt_one.trans hn) hm
  have hdvd : m ∣ n * m := dvd_mul_left m n
  have hcard : Nat.card (baseField p m (n * m)) = p ^ m := natCard_baseField hnm hdvd
  have hdim : Module.finrank (baseField p m (n * m)) (GaloisField p (n * m)) = n := by
    rw [finrank_baseField hm hnm hdvd, Nat.mul_div_cancel n hm]
  exact FiniteField.isPermutation_localMethodPoly_iff_of_eq hcard hdim hn
    (fun i ↦ mem_unitCircle.mp (ha i)) hexps

end WuYuanGaloisField

end Papers.arxiv_2407_12688
