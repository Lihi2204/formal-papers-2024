module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jooyoung Shin, "Jacobson radicals of Ore
   extensions", arXiv:2405.16342, https://arxiv.org/abs/2405.16342v3. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.OreExtension.Basic
public import PaperLib.Algebra.OreExtension.SigmaDerivation
public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import PaperLib.RingTheory.Nilpotent.Levitzki
public import Mathlib.RingTheory.Jacobson.Radical
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.Algebra.OreExtension.Degree
public import TauCeti.RingTheory.Jacobson.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Definitions, $q$-Skew Ore Leibniz Formula, and Basic Radical Stability (`arxiv-2405.16342`)

This module formalizes the foundational definitions and the opening results of Section 1 and
Section 2 of Jooyoung Shin, *"Jacobson radicals of Ore extensions"* (`arXiv:2405.16342v3`):

1. **Core predicates on $\sigma$ and $D$** (`main.tex:50,86`):
   - `IsLocallyTorsion`: an endomorphism/automorphism $\sigma$ is locally torsion if for every
     $a \in R$ there exists $n > 0$ such that $\sigma^n(a) = a$.
   - `IsLocallyNilpotent`: a $\sigma$-derivation $D$ is locally nilpotent if for every $a \in R$
     there exists $m > 0$ such that $D^m(a) = 0$.
   - `IsQSkewSigmaDerivation`: a $\sigma$-derivation $D$ on an $F$-algebra $R$ is $q$-skew for
     $q \in F$ if $D(\sigma(a)) = q \cdot \sigma(D(a))$ for all $a \in R$.
2. **Proposition 1 (`\label{p1}`, `main.tex:89-99`) and Proposition 2 (`\label{p2}`,
   `main.tex:104-109`)**:
   - `prop1_X_pow_mul_C`: in $R[x;\sigma,D]$, for any $q$-skew $\sigma$-derivation $D$,
     $x^k r = \sum_{i=0}^k \binom{k}{i}_q \sigma^i(D^{k-i}(r)) x^i$.
   - `prop1_qBinom_mul_eq_choose`: for any positive integer $m$, if $q$ is a primitive $m$-th root
     of unity in a domain/field $F$, then $\binom{km}{jm}_q = \binom{k}{j}$.
   - `prop2_X_pow_mul_C`: the $q = 1$ ($D\sigma = \sigma D$) specialization
     $x^k r = \sum_{i=0}^k \binom{k}{i} \sigma^i(D^{k-i}(r)) x^i$.
3. **Lemma 1 (`\label{l1}`, `main.tex:113-142`) and Lemma 2 (`\label{l2}`, `main.tex:145-156`)**:
   - `qSkewScaleAlgEquiv`: for an automorphism $\sigma$ and a $q$-skew $\sigma$-derivation $D$
     with $q \in F^\times$, the scaling map $\sigma^*(\sum a_i x^i) = \sum q^{-i} \sigma(a_i) x^i$
     is an $F$-algebra automorphism of $R[x;\sigma,D]$.
   - `lemma1_jacobson_inter_mapsTo_sigma`: $J(R[x;\sigma,D]) \cap R$ is closed under $\sigma$
     (and $\sigma^{-1}$).
   - `lemma2_jacobson_inter_mapsTo_deriv`: $J(R[x;\sigma,D]) \cap R$ is a two-sided ideal of $R$
     closed under $D$ (a $D$-ideal of $R$).
4. **Radical coefficient sets for Section 2** (`main.tex:168,187,242`):
   - `shiftedJacobsonLeftIdeal`: $K = \{r \in R \mid r x \in J(R[x;\sigma,D])\}$ (Example 1).
   - `leadingCoeffJacobsonSet`: $A = \{\mathrm{lc}(f) \mid f \in J(R[x;\sigma,D])\}$ (Lemma 3 and
     Theorem 1).
   - `oreCoeffMemSet`: $A[x;\sigma,D] = \{f \in R[x;\sigma,D] \mid \forall i,\; \mathrm{coeff}(f, i)
     \in A\}$.
-/

public section

namespace Papers.arxiv_2405_16342

open TauCeti TauCeti.OreExtension

/-! ### 1. Core Definitions on $\sigma$ and $D$ -/

/-- An endomorphism (or function) `σ : R → R` is **locally torsion** if for every `a : R` there
exists a positive integer `n > 0` such that `σ^[n] a = a` (`main.tex:50`). -/
def IsLocallyTorsion {R : Type*} (σ : R → R) : Prop :=
  ∀ a : R, ∃ n : ℕ, 0 < n ∧ σ^[n] a = a

theorem isLocallyTorsion_iff {R : Type*} (σ : R → R) :
    IsLocallyTorsion σ ↔ ∀ a : R, ∃ n : ℕ, 0 < n ∧ σ^[n] a = a :=
  Iff.rfl

/-- The identity map on `R` is locally torsion (with period `n = 1`). -/
theorem isLocallyTorsion_id (R : Type*) : IsLocallyTorsion (id : R → R) :=
  fun _ ↦ ⟨1, Nat.one_pos, rfl⟩

/-- A map (such as a $\sigma$-derivation) `D : R → R` is **locally nilpotent** if for every `a : R`
there exists a positive integer `m > 0` such that `D^[m] a = 0` (`main.tex:50`). -/
def IsLocallyNilpotent {R : Type*} [Zero R] (D : R → R) : Prop :=
  ∀ a : R, ∃ m : ℕ, 0 < m ∧ D^[m] a = 0

theorem isLocallyNilpotent_iff {R : Type*} [Zero R] (D : R → R) :
    IsLocallyNilpotent D ↔ ∀ a : R, ∃ m : ℕ, 0 < m ∧ D^[m] a = 0 :=
  Iff.rfl

/-- The zero map on `R` is locally nilpotent (with exponent `m = 1`). -/
theorem isLocallyNilpotent_zero (R : Type*) [Zero R] :
    IsLocallyNilpotent (0 : R → R) :=
  fun _ ↦ ⟨1, Nat.one_pos, rfl⟩

/-- A map `D : R → R` is **$q$-skew** with respect to `σ : R → R` and scalar `q : F` if
`D (σ a) = q • σ (D a)` for all `a : R` (`main.tex:86`). -/
def IsQSkewSigmaDerivation {F R : Type*} [SMul F R] (q : F) (σ D : R → R) : Prop :=
  ∀ a : R, D (σ a) = q • σ (D a)

theorem isQSkewSigmaDerivation_iff {F R : Type*} [SMul F R] (q : F) (σ D : R → R) :
    IsQSkewSigmaDerivation q σ D ↔ ∀ a : R, D (σ a) = q • σ (D a) :=
  Iff.rfl

/-- The zero $\sigma$-derivation is $q$-skew for every scalar `q : F`. -/
theorem isQSkewSigmaDerivation_zero {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    (q : F) (σ : R →ₐ[F] R) :
    IsQSkewSigmaDerivation q σ (0 : SigmaDerivation σ) := by
  intro a
  simp

/-- Commuting maps `D ∘ σ = σ ∘ D` are `1`-skew. -/
theorem isQSkewSigmaDerivation_one_of_commute {F R : Type*} [Monoid F] [MulAction F R]
    {σ D : R → R} (h : ∀ a : R, D (σ a) = σ (D a)) :
    IsQSkewSigmaDerivation (1 : F) σ D := by
  intro a
  rw [one_smul, h a]

/-! ### 2. Proposition 1: $q$-Skew Ore Leibniz Formula and $q$-Lucas Identity -/

/-- If `D` is $q$-skew with respect to an $F$-algebra endomorphism `σ`, then
`D (σ^[i] a) = (q ^ i) • σ^[i] (D a)` for every `i : ℕ` and `a : R`. -/
theorem isQSkew_deriv_iterate_sigma {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    {q : F} {σ : R →ₐ[F] R} {D : SigmaDerivation σ}
    (hq : IsQSkewSigmaDerivation q σ D) (i : ℕ) (a : R) :
    D ((σ : R → R)^[i] a) = (q ^ i) • ((σ : R → R)^[i] (D a)) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply', hq, ih, AlgHom.map_smul_of_tower, smul_smul, pow_succ',
      Function.iterate_succ_apply']

/-- If `D` is $q$-skew with respect to an $F$-algebra endomorphism `σ`, then
`D^[m] (σ a) = (q ^ m) • σ (D^[m] a)` for every `m : ℕ` and `a : R`. -/
theorem isQSkew_iterate_deriv_sigma {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    {q : F} {σ : R →ₐ[F] R} {D : SigmaDerivation σ}
    (hq : IsQSkewSigmaDerivation q σ D) (m : ℕ) (a : R) :
    (D : R → R)^[m] (σ a) = (q ^ m) • σ ((D : R → R)^[m] a) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, hq, smul_comm, ← smul_assoc, smul_eq_mul,
      ← pow_succ', Function.iterate_succ_apply']

/-- Iterated commutation relation `D^[m] (σ^[i] a) = (q ^ (m * i)) • σ^[i] (D^[m] a)` for a
$q$-skew $\sigma$-derivation `D`. -/
theorem isQSkew_iterate_deriv_iterate_sigma {F R : Type*} [CommSemiring F] [Semiring R]
    [Algebra F R] {q : F} {σ : R →ₐ[F] R} {D : SigmaDerivation σ}
    (hq : IsQSkewSigmaDerivation q σ D) (m i : ℕ) (a : R) :
    (D : R → R)^[m] ((σ : R → R)^[i] a) =
      (q ^ (m * i)) • ((σ : R → R)^[i] ((D : R → R)^[m] a)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, map_smul, isQSkew_deriv_iterate_sigma hq, smul_smul,
      ← pow_add, Function.iterate_succ_apply']
    congr 2
    ring

/-- **Proposition 1, part 1**: In an Ore extension $R[x;\sigma,D]$ over an
$F$-algebra $R$ with a $q$-skew $\sigma$-derivation $D$, for any $r \in R$ and $k \in \mathbb{N}$,
$$x^k r = \sum_{i=0}^k \binom{k}{i}_q \sigma^i(D^{k-i}(r)) x^i.$$ -/
theorem prop1_X_pow_mul_C {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    {q : F} {σ : R →ₐ[F] R} {D : SigmaDerivation σ}
    (hq : IsQSkewSigmaDerivation q σ D) (k : ℕ) (r : R) :
    (X : OreExtension σ D) ^ k * C r =
      ∑ i ∈ Finset.range (k + 1),
        qBinom q k i • (C ((σ : R → R)^[i] ((D : R → R)^[k - i] r)) * X ^ i) := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul, zero_add, Finset.sum_range_one, qBinom_zero_right, Nat.sub_zero,
      Function.iterate_zero_apply, one_smul, mul_one]
  | succ k ih =>
    rw [pow_succ', mul_assoc, ih, Finset.mul_sum]
    have hterm : ∀ i ∈ Finset.range (k + 1),
        (X : OreExtension σ D) *
          (qBinom q k i • (C ((σ : R → R)^[i] ((D : R → R)^[k - i] r)) * X ^ i)) =
        qBinom q k i •
          (C ((σ : R → R)^[i + 1] ((D : R → R)^[k - i] r)) * X ^ (i + 1)) +
        (q ^ i * qBinom q k i) •
          (C ((σ : R → R)^[i] ((D : R → R)^[k + 1 - i] r)) * X ^ i) := by
      intro i hi
      have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have hsub : k - i + 1 = k + 1 - i := by omega
      rw [mul_smul_comm, ← mul_assoc, X_mul_C, add_mul, smul_add,
        ← Function.iterate_succ_apply' (σ : R → R), isQSkew_deriv_iterate_sigma hq,
        ← Function.iterate_succ_apply' (D : R → R), Nat.succ_eq_add_one, Nat.succ_eq_add_one,
        hsub, mul_assoc (C ((σ : R → R)^[i + 1] ((D : R → R)^[k - i] r))), ← pow_succ',
        map_smul, smul_mul_assoc, smul_smul, mul_comm (qBinom q k i) (q ^ i)]
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (fun i ↦
      (q ^ i * qBinom q k i) •
        (C (σ := σ) (δ := D) ((σ : R → R)^[i] ((D : R → R)^[k + 1 - i] r)) * X ^ i))]
    rw [Finset.sum_range_succ (fun i ↦
      qBinom q k i •
        (C (σ := σ) (δ := D) ((σ : R → R)^[i + 1] ((D : R → R)^[k - i] r)) * X ^ (i + 1)))]
    rw [Finset.sum_range_succ' (fun i ↦
      qBinom q (k + 1) i •
        (C (σ := σ) (δ := D) ((σ : R → R)^[i] ((D : R → R)^[k + 1 - i] r)) * X ^ i)) (k + 1)]
    rw [Finset.sum_range_succ (fun i ↦
      qBinom q (k + 1) (i + 1) •
        (C (σ := σ) (δ := D) ((σ : R → R)^[i + 1] ((D : R → R)^[k + 1 - (i + 1)] r)) *
          X ^ (i + 1))) k]
    simp only [qBinom_zero_right, pow_zero, one_mul, Nat.sub_zero, Function.iterate_zero_apply,
      qBinom_self, Nat.sub_self]
    have hmid :
        (∑ i ∈ Finset.range k,
          qBinom q k i •
            (C (σ := σ) (δ := D) ((σ : R → R)^[i + 1] ((D : R → R)^[k - i] r)) * X ^ (i + 1))) +
        (∑ i ∈ Finset.range k,
          (q ^ (i + 1) * qBinom q k (i + 1)) •
            (C (σ := σ) (δ := D) ((σ : R → R)^[i + 1] ((D : R → R)^[k + 1 - (i + 1)] r)) *
              X ^ (i + 1))) =
        ∑ i ∈ Finset.range k,
          qBinom q (k + 1) (i + 1) •
            (C (σ := σ) (δ := D) ((σ : R → R)^[i + 1] ((D : R → R)^[k + 1 - (i + 1)] r)) *
              X ^ (i + 1)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Nat.add_sub_add_right, ← add_smul, add_comm (qBinom q k i), ← qBinom_succ_succ]
    have h_rearrange :
        (∑ i ∈ Finset.range k,
          qBinom q k i •
            (C (σ := σ) (δ := D) ((σ : R → R)^[i + 1] ((D : R → R)^[k - i] r)) * X ^ (i + 1)) +
          (1 : F) • (C (σ := σ) (δ := D) ((σ : R → R)^[k + 1] r) * X ^ (k + 1))) +
        (∑ i ∈ Finset.range k,
          (q ^ (i + 1) * qBinom q k (i + 1)) •
            (C (σ := σ) (δ := D) ((σ : R → R)^[i + 1] ((D : R → R)^[k + 1 - (i + 1)] r)) *
              X ^ (i + 1)) +
          (1 : F) • C (σ := σ) (δ := D) ((D : R → R)^[k + 1] r)) =
        (∑ i ∈ Finset.range k,
          qBinom q (k + 1) (i + 1) •
            (C (σ := σ) (δ := D) ((σ : R → R)^[i + 1] ((D : R → R)^[k + 1 - (i + 1)] r)) *
              X ^ (i + 1)) +
          (1 : F) • (C (σ := σ) (δ := D) ((σ : R → R)^[k + 1] r) * X ^ (k + 1))) +
          (1 : F) • C (σ := σ) (δ := D) ((D : R → R)^[k + 1] r) := by
      rw [← hmid]
      abel
    simpa only [pow_zero, mul_one] using h_rearrange

/-- Monomial expansion form of Proposition 1:
$x^k r = \sum_{i=0}^k \mathrm{monomial}\ i\ (\binom{k}{i}_q \cdot \sigma^i(D^{k-i}(r)))$. -/
theorem prop1_X_pow_mul_C_eq_sum_monomial {F R : Type*} [CommSemiring F] [Semiring R]
    [Algebra F R] {q : F} {σ : R →ₐ[F] R} {D : SigmaDerivation σ}
    (hq : IsQSkewSigmaDerivation q σ D) (k : ℕ) (r : R) :
    (X : OreExtension σ D) ^ k * C r =
      ∑ i ∈ Finset.range (k + 1),
        monomial i (qBinom q k i • ((σ : R → R)^[i] ((D : R → R)^[k - i] r))) := by
  rw [prop1_X_pow_mul_C hq]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [X_pow_eq_monomial, C_mul_monomial, mul_one, smul_monomial]

/-- Coefficient extraction for $x^k r$ under a $q$-skew $\sigma$-derivation (Proposition 1). -/
theorem coeff_X_pow_mul_C_of_isQSkew {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    {q : F} {σ : R →ₐ[F] R} {D : SigmaDerivation σ}
    (hq : IsQSkewSigmaDerivation q σ D) (k : ℕ) (r : R) (j : ℕ) :
    coeff ((X : OreExtension σ D) ^ k * C r) j =
      if j ≤ k then qBinom q k j • ((σ : R → R)^[j] ((D : R → R)^[k - j] r)) else 0 := by
  rw [prop1_X_pow_mul_C_eq_sum_monomial hq, finsetSum_coeff]
  simp only [coeff_monomial]
  by_cases hjk : j ≤ k
  · rw [ite_eq_left hjk, Finset.sum_ite_eq']
    simp [Finset.mem_range, Nat.lt_succ_of_le hjk]
  · rw [ite_eq_right hjk, Finset.sum_eq_zero]
    intro i hi
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [ite_eq_right (by omega)]

/-- If `q` is a primitive `m`-th root of unity in a commutative domain `F`, then for every
`1 ≤ s < m`, `qBinom q (k * m) (j * m + s) = 0`. -/
theorem qBinom_mul_add_eq_zero_of_isPrimitiveRoot {F : Type*} [CommRing F] [IsDomain F]
    {q : F} {m : ℕ} (hq : IsPrimitiveRoot q m) (k j : ℕ) {s : ℕ} (hs1 : 1 ≤ s) (hsm : s < m) :
    qBinom q (k * m) (j * m + s) = 0 := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  induction s' with
  | zero =>
    have hid := qBinom_mul_pow_sub_one_ring q (k * m) (j * m)
    have hpow_right : q ^ (k * m - j * m) - 1 = 0 := by
      rw [← Nat.sub_mul, pow_mul', hq.pow_eq_one, one_pow, sub_self]
    rw [hpow_right, mul_zero] at hid
    have hpow_left : q ^ (j * m + 1) - 1 ≠ 0 := by
      rw [pow_add, pow_mul', hq.pow_eq_one, one_pow, one_mul, pow_one, sub_ne_zero]
      exact hq.ne_one (by omega)
    exact (mul_eq_zero.mp hid).resolve_right hpow_left
  | succ s' ih =>
    have hid := qBinom_mul_pow_sub_one_ring q (k * m) (j * m + (s' + 1))
    rw [ih (Nat.succ_pos _) (by omega), zero_mul, ← add_assoc] at hid
    have hpow_left : q ^ (j * m + (s' + 1) + 1) - 1 ≠ 0 := by
      rw [add_assoc, pow_add, pow_mul', hq.pow_eq_one, one_pow, one_mul, sub_ne_zero]
      intro hq_eq
      rw [hq.pow_eq_one_iff_dvd] at hq_eq
      exact Nat.not_le_of_gt hsm (Nat.le_of_dvd (by omega) hq_eq)
    exact (mul_eq_zero.mp hid).resolve_right hpow_left

/-- For a primitive `m`-th root of unity `q` in a commutative domain `F`, and any `t < m` and
`s < m`, `qBinom q (k * m + t) (j * m + s) = qBinom q t s * qBinom q (k * m) (j * m)`. -/
theorem qBinom_mul_add_eq_mul_of_isPrimitiveRoot {F : Type*} [CommRing F] [IsDomain F]
    {q : F} {m : ℕ} (hq : IsPrimitiveRoot q m) (k : ℕ) {t : ℕ} (htm : t < m)
    (j : ℕ) {s : ℕ} (hsm : s < m) :
    qBinom q (k * m + t) (j * m + s) = qBinom q t s * qBinom q (k * m) (j * m) := by
  induction t generalizing j s with
  | zero =>
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp
    · rw [add_zero, qBinom_mul_add_eq_zero_of_isPrimitiveRoot hq k j hs hsm,
        qBinom_eq_zero_of_lt q hs, zero_mul]
  | succ t ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · rcases Nat.eq_zero_or_pos j with rfl | hj
      · simp [qBinom_zero_right]
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
        have hm1 : 1 ≤ m := by omega
        have hcol : (j' + 1) * m + 0 = j' * m + (m - 1) + 1 := by
          rw [add_zero, Nat.add_mul, one_mul, add_assoc, Nat.sub_add_cancel hm1]
        have ih0 := ih (by omega) (j' + 1) (s := 0) (by omega)
        rw [add_zero] at ih0
        rw [Nat.succ_eq_add_one, ← Nat.add_assoc (k * m) t 1, hcol, qBinom_succ_succ, ← hcol,
          add_zero, pow_mul', hq.pow_eq_one, one_pow, one_mul, ih0,
          ih (by omega) j' (s := m - 1) (by omega),
          qBinom_eq_zero_of_lt q (show t < m - 1 by omega), zero_mul, add_zero,
          qBinom_zero_right, qBinom_zero_right]
    · obtain ⟨s', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
      have ih1 := ih (by omega) j (s := s' + 1) hsm
      rw [← add_assoc] at ih1
      rw [Nat.succ_eq_add_one, ← Nat.add_assoc (k * m) t 1, ← Nat.add_assoc (j * m) s' 1,
        qBinom_succ_succ, ih1, ih (by omega) j (s := s') (by omega),
        show j * m + s' + 1 = j * m + (s' + 1) by omega, pow_add, pow_mul', hq.pow_eq_one,
        one_pow, one_mul, ← mul_assoc, ← add_mul, ← qBinom_succ_succ]

/-- **Proposition 1, part 2**: For any positive integer $m > 0$, if $q$ is a
primitive $m$-th root of unity in a commutative domain (or field) $F$, then
$$\binom{km}{jm}_q = \binom{k}{j}.$$ -/
theorem prop1_qBinom_mul_eq_choose {F : Type*} [CommRing F] [IsDomain F]
    {q : F} {m : ℕ} (hm : 0 < m) (hq : IsPrimitiveRoot q m) (k j : ℕ) :
    qBinom q (k * m) (j * m) = (k.choose j : F) := by
  induction k generalizing j with
  | zero =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp
    · rw [zero_mul, qBinom_eq_zero_of_lt q (Nat.mul_pos hj hm), Nat.choose_eq_zero_of_lt hj,
        Nat.cast_zero]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · simp [qBinom_zero_right]
    · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hj)
      rw [Nat.succ_eq_add_one]
      have hrow : (k + 1) * m = k * m + (m - 1) + 1 := by
        rw [Nat.add_mul, one_mul, add_assoc, Nat.sub_add_cancel hm]
      have hcol : (j' + 1) * m = j' * m + (m - 1) + 1 := by
        rw [Nat.add_mul, one_mul, add_assoc, Nat.sub_add_cancel hm]
      rw [hrow, hcol, qBinom_succ_succ, ← hcol, pow_mul', hq.pow_eq_one, one_pow, one_mul,
        show (j' + 1) * m = (j' + 1) * m + 0 by omega,
        qBinom_mul_add_eq_mul_of_isPrimitiveRoot hq k (Nat.sub_lt hm Nat.one_pos) (j' + 1) hm,
        ← add_zero ((j' + 1) * m), add_zero, qBinom_zero_right, one_mul,
        qBinom_mul_add_eq_mul_of_isPrimitiveRoot hq k (Nat.sub_lt hm Nat.one_pos) j'
          (Nat.sub_lt hm Nat.one_pos),
        qBinom_self, one_mul, ih (j' + 1), ih j', add_comm, Nat.choose_succ_succ, Nat.cast_add]

/-- **Proposition 2 (`\label{p2}`, `main.tex:104-109`)**: Let $\sigma$ be an endomorphism of $R$
and $D$ be a $\sigma$-derivation on $R$ with $D \sigma = \sigma D$. Then for any $r \in R$ and
$k \in \mathbb{N}$,
$$x^k r = \sum_{i=0}^k \binom{k}{i} \sigma^i(D^{k-i}(r)) x^i.$$ -/
theorem prop2_X_pow_mul_C {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    {σ : R →ₐ[F] R} {D : SigmaDerivation σ}
    (hcomm : ∀ a : R, D (σ a) = σ (D a)) (k : ℕ) (r : R) :
    (X : OreExtension σ D) ^ k * C r =
      ∑ i ∈ Finset.range (k + 1),
        (k.choose i) • (C ((σ : R → R)^[i] ((D : R → R)^[k - i] r)) * X ^ i) := by
  have hq : IsQSkewSigmaDerivation (1 : F) σ D := isQSkewSigmaDerivation_one_of_commute hcomm
  rw [prop1_X_pow_mul_C hq k r]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [qBinom_one_eq_choose, Nat.cast_smul_eq_nsmul]

/-- Monomial expansion form of Proposition 2 (`\label{p2}`, `main.tex:104-109`). -/
theorem prop2_X_pow_mul_C_eq_sum_monomial {F R : Type*} [CommSemiring F] [Semiring R]
    [Algebra F R] {σ : R →ₐ[F] R} {D : SigmaDerivation σ}
    (hcomm : ∀ a : R, D (σ a) = σ (D a)) (k : ℕ) (r : R) :
    (X : OreExtension σ D) ^ k * C r =
      ∑ i ∈ Finset.range (k + 1),
        monomial i ((k.choose i) • ((σ : R → R)^[i] ((D : R → R)^[k - i] r))) := by
  rw [prop2_X_pow_mul_C hcomm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [X_pow_eq_monomial, C_mul_monomial, mul_one, smul_monomial]

/-! ### 3. Lemma 1 and Lemma 2: Scaling Automorphism and $D$-Ideals -/

/-- If `σ : R ≃ₐ[F] R` is an $F$-algebra automorphism, `q : Fˣ` is a unit, and `D` is $q$-skew
with respect to `σ`, then `D` is $q^{-1}$-skew with respect to `σ.symm`:
`D (σ.symm a) = (↑q⁻¹ : F) • σ.symm (D a)`. -/
theorem isQSkew_symm {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    {q : Fˣ} {σ : R ≃ₐ[F] R} {D : SigmaDerivation σ.toAlgHom}
    (hq : IsQSkewSigmaDerivation (q : F) σ.toAlgHom D) (a : R) :
    D (σ.symm a) = (↑q⁻¹ : F) • σ.symm (D a) := by
  have h1 := hq (σ.symm a)
  rw [AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply] at h1
  have h2 : (↑q⁻¹ : F) • σ.symm (D a) = (↑q⁻¹ : F) • σ.symm ((q : F) • σ (D (σ.symm a))) :=
    congrArg (fun x ↦ (↑q⁻¹ : F) • σ.symm x) h1
  rw [map_smul, AlgEquiv.symm_apply_apply, smul_smul, Units.inv_mul, one_smul] at h2
  exact h2.symm

/-- We verify the Ore relation for `CAlgHom.comp σ` and `(↑q⁻¹ : F) • X`. -/
theorem qSkewScale_oreRelation {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    {q : Fˣ} {σ : R →ₐ[F] R} {D : SigmaDerivation σ}
    (hq : IsQSkewSigmaDerivation (q : F) σ D) (a : R) :
    ((↑q⁻¹ : F) • (X : OreExtension σ D)) * (CAlgHom.comp σ) a =
      (CAlgHom.comp σ) (σ a) * ((↑q⁻¹ : F) • X) + (CAlgHom.comp σ) (D a) := by
  simp only [AlgHom.comp_apply, CAlgHom_eq_C]
  rw [smul_mul_assoc, X_mul_C, smul_add, mul_smul_comm, hq a, LinearMap.map_smul, smul_smul,
    Units.inv_mul, one_smul]

/-- The $F$-algebra endomorphism $\sigma^* : R[x;\sigma,D] \to R[x;\sigma,D]$ defined in the proof
of Lemma 1 by $\sigma^*(\sum_{i=0}^n a_i x^i) = \sum_{i=0}^n q^{-i} \sigma(a_i) x^i$,
constructed via the universal property `TauCeti.OreExtension.liftAlgHom`. -/
noncomputable def qSkewScaleAlgHom {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    (q : Fˣ) {σ : R →ₐ[F] R} {D : SigmaDerivation σ}
    (hq : IsQSkewSigmaDerivation (q : F) σ D) :
    OreExtension σ D →ₐ[F] OreExtension σ D :=
  liftAlgHom (CAlgHom.comp σ) ((↑q⁻¹ : F) • X) (qSkewScale_oreRelation hq)

@[simp]
theorem qSkewScaleAlgHom_C {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    (q : Fˣ) {σ : R →ₐ[F] R} {D : SigmaDerivation σ}
    (hq : IsQSkewSigmaDerivation (q : F) σ D) (a : R) :
    qSkewScaleAlgHom q hq (C a) = C (σ a) := by
  simp [qSkewScaleAlgHom]

@[simp]
theorem qSkewScaleAlgHom_X {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    (q : Fˣ) {σ : R →ₐ[F] R} {D : SigmaDerivation σ}
    (hq : IsQSkewSigmaDerivation (q : F) σ D) :
    qSkewScaleAlgHom q hq X = (↑q⁻¹ : F) • X := by
  simp [qSkewScaleAlgHom]

theorem qSkewScaleAlgHom_monomial {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    (q : Fˣ) {σ : R →ₐ[F] R} {D : SigmaDerivation σ}
    (hq : IsQSkewSigmaDerivation (q : F) σ D) (i : ℕ) (a : R) :
    qSkewScaleAlgHom q hq (monomial i a) = monomial i ((↑(q⁻¹ ^ i) : F) • σ a) := by
  have hm : (monomial i a : OreExtension σ D) = C a * X ^ i := by
    rw [X_pow_eq_monomial, C_mul_monomial, mul_one]
  rw [hm, map_mul, map_pow, qSkewScaleAlgHom_C, qSkewScaleAlgHom_X, smul_pow, mul_smul_comm,
    X_pow_eq_monomial, C_mul_monomial, mul_one, smul_monomial, Units.val_pow_eq_pow_val]

@[simp]
theorem coeff_qSkewScaleAlgHom {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    (q : Fˣ) {σ : R →ₐ[F] R} {D : SigmaDerivation σ}
    (hq : IsQSkewSigmaDerivation (q : F) σ D) (p : OreExtension σ D) (i : ℕ) :
    coeff (qSkewScaleAlgHom q hq p) i = (↑(q⁻¹ ^ i) : F) • σ (coeff p i) := by
  conv_lhs => rw [← sum_monomial_eq p, map_sum, finsetSum_coeff]
  simp only [qSkewScaleAlgHom_monomial, coeff_monomial]
  by_cases hi : i ∈ p.toFinsupp.support
  · rw [Finset.sum_ite_eq' p.toFinsupp.support i, ite_eq_left hi]
  · rw [Finset.sum_ite_eq' p.toFinsupp.support i, ite_eq_right hi]
    have h0 : coeff p i = 0 := by
      rw [coeff_def]
      exact Finsupp.notMem_support_iff.mp hi
    simp [h0]

/-- The inverse Ore relation for `(CAlgHom.comp σ.symm.toAlgHom)` and `(q : F) • X`. -/
theorem qSkewScaleInv_oreRelation {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    {q : Fˣ} {σ : R ≃ₐ[F] R} {D : SigmaDerivation σ.toAlgHom}
    (hq : IsQSkewSigmaDerivation (q : F) σ.toAlgHom D) (a : R) :
    ((q : F) • (X : OreExtension σ.toAlgHom D)) *
        ((CAlgHom (k := F) (σ := σ.toAlgHom) (δ := D)).comp σ.symm.toAlgHom) a =
      ((CAlgHom (k := F) (σ := σ.toAlgHom) (δ := D)).comp σ.symm.toAlgHom) (σ.toAlgHom a) *
          ((q : F) • X) +
        ((CAlgHom (k := F) (σ := σ.toAlgHom) (δ := D)).comp σ.symm.toAlgHom) (D a) := by
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, CAlgHom_eq_C, AlgEquiv.symm_apply_apply]
  rw [smul_mul_assoc, X_mul_C, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply, smul_add,
    mul_smul_comm, isQSkew_symm hq a, LinearMap.map_smul, smul_smul, Units.mul_inv, one_smul]

/-- The inverse $F$-algebra endomorphism $(\sigma^*)^{-1} : R[x;\sigma,D] \to R[x;\sigma,D]$
sending $\sum_{i=0}^n a_i x^i \mapsto \sum_{i=0}^n q^i \sigma^{-1}(a_i) x^i$. -/
noncomputable def qSkewScaleInvAlgHom {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    (q : Fˣ) {σ : R ≃ₐ[F] R} {D : SigmaDerivation σ.toAlgHom}
    (hq : IsQSkewSigmaDerivation (q : F) σ.toAlgHom D) :
    OreExtension σ.toAlgHom D →ₐ[F] OreExtension σ.toAlgHom D :=
  liftAlgHom
    ((CAlgHom (k := F) (σ := σ.toAlgHom) (δ := D)).comp σ.symm.toAlgHom)
    ((q : F) • X)
    (qSkewScaleInv_oreRelation hq)

@[simp]
theorem qSkewScaleInvAlgHom_C {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    (q : Fˣ) {σ : R ≃ₐ[F] R} {D : SigmaDerivation σ.toAlgHom}
    (hq : IsQSkewSigmaDerivation (q : F) σ.toAlgHom D) (a : R) :
    qSkewScaleInvAlgHom q hq (C a) = C (σ.symm a) := by
  simp [qSkewScaleInvAlgHom]

@[simp]
theorem qSkewScaleInvAlgHom_X {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    (q : Fˣ) {σ : R ≃ₐ[F] R} {D : SigmaDerivation σ.toAlgHom}
    (hq : IsQSkewSigmaDerivation (q : F) σ.toAlgHom D) :
    qSkewScaleInvAlgHom q hq X = (q : F) • X := by
  simp [qSkewScaleInvAlgHom]

/-- The $F$-algebra automorphism $\sigma^* : R[x;\sigma,D] \simeqₐ[F] R[x;\sigma,D]$ from the proof
of Lemma 1, sending
$\sum_{i=0}^n a_i x^i \mapsto \sum_{i=0}^n q^{-i} \sigma(a_i) x^i$. -/
noncomputable def qSkewScaleAlgEquiv {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    (q : Fˣ) {σ : R ≃ₐ[F] R} {D : SigmaDerivation σ.toAlgHom}
    (hq : IsQSkewSigmaDerivation (q : F) σ.toAlgHom D) :
    OreExtension σ.toAlgHom D ≃ₐ[F] OreExtension σ.toAlgHom D :=
  AlgEquiv.ofAlgHom
    (qSkewScaleAlgHom q hq)
    (qSkewScaleInvAlgHom q hq)
    (algHom_ext
      (fun a ↦ by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, qSkewScaleInvAlgHom_C,
          qSkewScaleAlgHom_C, AlgEquiv.coe_toAlgHom, AlgEquiv.apply_symm_apply])
      (by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, qSkewScaleInvAlgHom_X, map_smul,
          qSkewScaleAlgHom_X, smul_smul, Units.mul_inv, one_smul]))
    (algHom_ext
      (fun a ↦ by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, qSkewScaleAlgHom_C,
          qSkewScaleInvAlgHom_C, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply])
      (by
        simp only [AlgHom.comp_apply, AlgHom.id_apply, qSkewScaleAlgHom_X, map_smul,
          qSkewScaleInvAlgHom_X, smul_smul, Units.inv_mul, one_smul]))

@[simp]
theorem qSkewScaleAlgEquiv_C {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    (q : Fˣ) {σ : R ≃ₐ[F] R} {D : SigmaDerivation σ.toAlgHom}
    (hq : IsQSkewSigmaDerivation (q : F) σ.toAlgHom D) (a : R) :
    qSkewScaleAlgEquiv q hq (C a) = C (σ a) :=
  qSkewScaleAlgHom_C q hq a

@[simp]
theorem qSkewScaleAlgEquiv_X {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    (q : Fˣ) {σ : R ≃ₐ[F] R} {D : SigmaDerivation σ.toAlgHom}
    (hq : IsQSkewSigmaDerivation (q : F) σ.toAlgHom D) :
    qSkewScaleAlgEquiv q hq X = (↑q⁻¹ : F) • X :=
  qSkewScaleAlgHom_X q hq

@[simp]
theorem qSkewScaleAlgEquiv_symm_C {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    (q : Fˣ) {σ : R ≃ₐ[F] R} {D : SigmaDerivation σ.toAlgHom}
    (hq : IsQSkewSigmaDerivation (q : F) σ.toAlgHom D) (a : R) :
    (qSkewScaleAlgEquiv q hq).symm (C a) = C (σ.symm a) :=
  qSkewScaleInvAlgHom_C q hq a

@[simp]
theorem qSkewScaleAlgEquiv_symm_X {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    (q : Fˣ) {σ : R ≃ₐ[F] R} {D : SigmaDerivation σ.toAlgHom}
    (hq : IsQSkewSigmaDerivation (q : F) σ.toAlgHom D) :
    (qSkewScaleAlgEquiv q hq).symm X = (q : F) • X :=
  qSkewScaleInvAlgHom_X q hq

/-- Any ring isomorphism `e : A ≃+* B` maps `Ring.jacobson A` onto `Ring.jacobson B`. -/
theorem RingEquiv.mem_jacobson_iff {A B : Type*} [Ring A] [Ring B] (e : A ≃+* B) {x : A} :
    e x ∈ Ring.jacobson B ↔ x ∈ Ring.jacobson A := by
  simp only [TauCeti.Ring.mem_jacobson_iff_isUnit_one_add_mul_left]
  constructor
  · intro h y
    have hy : IsUnit (e.symm (1 + e y * e x)) := (h (e y)).map e.symm
    simpa only [map_add, map_one, map_mul, RingEquiv.symm_apply_apply] using hy
  · intro h y
    have hy : IsUnit (e (1 + e.symm y * x)) := (h (e.symm y)).map e
    simpa only [map_add, map_one, map_mul, RingEquiv.apply_symm_apply] using hy

/-- The contraction ideal $J(R[x;\sigma,D]) \cap R$ as a two-sided ideal of $R$. -/
noncomputable def jacobsonInterIdeal {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    (σ : R →ₐ[F] R) (D : SigmaDerivation σ) : Ideal R :=
  (Ring.jacobson (OreExtension σ D)).comap CRingHom

@[simp]
theorem mem_jacobsonInterIdeal_iff {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    {σ : R →ₐ[F] R} {D : SigmaDerivation σ} {a : R} :
    a ∈ jacobsonInterIdeal σ D ↔ (C a : OreExtension σ D) ∈ Ring.jacobson (OreExtension σ D) := by
  simp [jacobsonInterIdeal, CRingHom_eq_C]

/-- The contraction $J(R[x;\sigma,D]) \cap R$ is a two-sided ideal of $R$. -/
scoped instance instIsTwoSidedJacobsonInterIdeal {F R : Type*} [CommSemiring F] [Ring R]
    [Algebra F R] (σ : R →ₐ[F] R) (D : SigmaDerivation σ) :
    (jacobsonInterIdeal σ D).IsTwoSided where
  mul_mem_of_left {a} b ha := by
    rw [mem_jacobsonInterIdeal_iff] at ha ⊢
    rw [C_mul]
    exact Ideal.mul_mem_right (C b) _ ha

/-- **Lemma 1 (`\label{l1}`, `main.tex:113-142`)**: Let $\sigma$ be an automorphism on an
$F$-algebra $R$ and $D$ be a $q$-skew $\sigma$-derivation on $R$ ($q \in F^\times$). Then
$J(R[x;\sigma,D]) \cap R$ is closed under $\sigma$. -/
theorem lemma1_jacobson_inter_mapsTo_sigma {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    {q : Fˣ} {σ : R ≃ₐ[F] R} {D : SigmaDerivation σ.toAlgHom}
    (hq : IsQSkewSigmaDerivation (q : F) σ.toAlgHom D) {a : R}
    (ha : a ∈ jacobsonInterIdeal σ.toAlgHom D) :
    σ a ∈ jacobsonInterIdeal σ.toAlgHom D := by
  rw [mem_jacobsonInterIdeal_iff] at ha ⊢
  rw [← qSkewScaleAlgEquiv_C q hq a]
  exact (RingEquiv.mem_jacobson_iff (qSkewScaleAlgEquiv q hq).toRingEquiv).mpr ha

/-- Moreover, $J(R[x;\sigma,D]) \cap R$ is closed under $\sigma^{-1}$, so it is
$\sigma$-invariant. -/
theorem lemma1_jacobson_inter_mapsTo_sigma_symm {F R : Type*} [CommSemiring F] [Ring R]
    [Algebra F R] {q : Fˣ} {σ : R ≃ₐ[F] R} {D : SigmaDerivation σ.toAlgHom}
    (hq : IsQSkewSigmaDerivation (q : F) σ D) {a : R}
    (ha : a ∈ jacobsonInterIdeal σ.toAlgHom D) :
    σ.symm a ∈ jacobsonInterIdeal σ.toAlgHom D := by
  rw [mem_jacobsonInterIdeal_iff] at ha ⊢
  rw [← qSkewScaleAlgEquiv_symm_C q hq a]
  exact (RingEquiv.mem_jacobson_iff (qSkewScaleAlgEquiv q hq).symm.toRingEquiv).mpr ha

/-- **Lemma 2 (`\label{l2}`, `main.tex:145-156`)**: Let $R$ be an $F$-algebra, $\sigma$ be an
automorphism of $R$, and $D$ be a $q$-skew $\sigma$-derivation on $R$ ($q \in F^\times$). Then
$J(R[x;\sigma,D]) \cap R$ is a $D$-ideal of $R$ (a two-sided ideal of $R$ closed under $D$). -/
theorem lemma2_jacobson_inter_mapsTo_deriv {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    {q : Fˣ} {σ : R ≃ₐ[F] R} {D : SigmaDerivation σ.toAlgHom}
    (hq : IsQSkewSigmaDerivation (q : F) σ.toAlgHom D) {a : R}
    (ha : a ∈ jacobsonInterIdeal σ.toAlgHom D) :
    D a ∈ jacobsonInterIdeal σ.toAlgHom D := by
  have hσa : σ a ∈ jacobsonInterIdeal σ.toAlgHom D := lemma1_jacobson_inter_mapsTo_sigma hq ha
  rw [mem_jacobsonInterIdeal_iff] at ha hσa ⊢
  have hxa : (X : OreExtension σ.toAlgHom D) * C a ∈ Ring.jacobson (OreExtension σ.toAlgHom D) :=
    Ideal.mul_mem_left _ X ha
  have hσax :
      (C (σ a) : OreExtension σ.toAlgHom D) * X ∈ Ring.jacobson (OreExtension σ.toAlgHom D) :=
    Ideal.mul_mem_right X _ hσa
  have hsub :
      (X : OreExtension σ.toAlgHom D) * C a - C (σ a) * X ∈
        Ring.jacobson (OreExtension σ.toAlgHom D) :=
    sub_mem hxa hσax
  have heq : (X : OreExtension σ.toAlgHom D) * C a - C (σ a) * X = C (D a) := by
    rw [X_mul_C]
    exact add_sub_cancel_left (C (σ a) * X) (C (D a))
  rwa [heq] at hsub

/-! ### 4. Radical Coefficient Sets for Section 2 (`main.tex:168,187,242`) -/

/-- The left ideal $K = \{r \in R \mid r x \in J(R[x;\sigma,D])\}$ of $R$ used in Example 1
(`\label{ex1}`, `main.tex:168`). -/
noncomputable def shiftedJacobsonLeftIdeal {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    (σ : R →ₐ[F] R) (D : SigmaDerivation σ) : Ideal R where
  carrier := {r : R | (C r : OreExtension σ D) * X ∈ Ring.jacobson (OreExtension σ D)}
  zero_mem' := by simp
  add_mem' {a b} ha hb := by
    change (C (a + b) : OreExtension σ D) * X ∈ Ring.jacobson (OreExtension σ D)
    rw [map_add, add_mul]
    exact add_mem ha hb
  smul_mem' r {a} ha := by
    change (C (r * a) : OreExtension σ D) * X ∈ Ring.jacobson (OreExtension σ D)
    rw [C_mul, mul_assoc]
    exact Ideal.mul_mem_left _ (C r) ha

@[simp]
theorem mem_shiftedJacobsonLeftIdeal_iff {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    {σ : R →ₐ[F] R} {D : SigmaDerivation σ} {r : R} :
    r ∈ shiftedJacobsonLeftIdeal σ D ↔
      (C r : OreExtension σ D) * X ∈ Ring.jacobson (OreExtension σ D) :=
  Iff.rfl

/-- The set $A = \{\mathrm{lc}(f) \mid f \in J(R[x;\sigma,D])\}$ of all leading coefficients of
polynomials in $J(R[x;\sigma,D])$ (Lemma 3 `\label{l3}` and Theorem 1 `\label{t1}`,
`main.tex:187,242`). Note that $\mathrm{lc}(0) = 0 \in A$. -/
def leadingCoeffJacobsonSet {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    (σ : R →ₐ[F] R) (D : SigmaDerivation σ) : Set R :=
  {a : R | ∃ f ∈ Ring.jacobson (OreExtension σ D), leadingCoeff f = a}

theorem mem_leadingCoeffJacobsonSet_iff {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    {σ : R →ₐ[F] R} {D : SigmaDerivation σ} {a : R} :
    a ∈ leadingCoeffJacobsonSet σ D ↔
      ∃ f ∈ Ring.jacobson (OreExtension σ D), leadingCoeff f = a :=
  Iff.rfl

theorem zero_mem_leadingCoeffJacobsonSet {F R : Type*} [CommSemiring F] [Ring R] [Algebra F R]
    (σ : R →ₐ[F] R) (D : SigmaDerivation σ) :
    (0 : R) ∈ leadingCoeffJacobsonSet σ D :=
  ⟨0, zero_mem _, leadingCoeff_zero⟩

/-- The set $A[x;\sigma,D] = \{f \in R[x;\sigma,D] \mid \forall i,\; \mathrm{coeff}(f, i) \in A\}$
of Ore polynomials with all coefficients in `A` (`main.tex:181,243`). -/
def oreCoeffMemSet {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    (σ : R →ₐ[F] R) (D : SigmaDerivation σ) (A : Set R) : Set (OreExtension σ D) :=
  {f : OreExtension σ D | ∀ i : ℕ, coeff f i ∈ A}

theorem mem_oreCoeffMemSet_iff {F R : Type*} [CommSemiring F] [Semiring R] [Algebra F R]
    {σ : R →ₐ[F] R} {D : SigmaDerivation σ} {A : Set R} {f : OreExtension σ D} :
    f ∈ oreCoeffMemSet σ D A ↔ ∀ i : ℕ, coeff f i ∈ A :=
  Iff.rfl

end Papers.arxiv_2405_16342
