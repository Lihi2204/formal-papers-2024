module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soniya Takshak, Giorgos Kapetanakis,
   Rajendra Kumar Sharma, "$\mathbb{F}_q$-primitive points on varieties over finite fields",
   arXiv:2410.03836 (v1), https://arxiv.org/abs/2410.03836. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.MulChar.Duality
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Totient

/-!
# Basic Definitions for $r$-Primitive Elements and Freeness over Finite Fields

This module formalizes the foundational definitions and algebraic equivalences from Sections 1 and 2
of Takshak, Kapetanakis, and Sharma (`arXiv:2410.03836v1`):

- The coprime-quotient operation $a_{(b)} = a / \gcd(a, b)$ (`partCoprime`), the square-free
  divisor count $W(n) = 2^{\omega(n)}$ (`squarefreeDivisorCount`), and the totient ratio
  $\theta(n) = \phi(n) / n$ (`totientRatio`).
- Primitive elements (`IsPrimitive`), $r$-primitive elements of multiplicative order $(q - 1)/r$
  (`IsRPrimitive`), $e$-free elements (`IsEFree`), and $(R, r)$-free elements (`IsRFFree`) of a
  finite field $\mathbb{F}_q$, together with the equivalence between $r$-primitivity of $w$ and
  existence of a primitive $r$-th root $\gamma$ with $\gamma^r = w$, and equivalences between
  primitivity / $r$-primitivity and $(q - 1)$-freeness / $((q - 1)/r, r)$-freeness.
- The paper's zero-extension convention for multiplicative characters (`extMulChar`, where
  $\chi_1(0) = 1$ and $\chi(0) = 0$ for $\chi \ne \chi_1$) and the character-sum indicator
  functions $\rho_e$ (`eFreeCharFun`) and $\mathbb{I}_{R, r}$ (`rfFreeCharFun`).

## Main declarations

- `Papers.«arxiv-2410.03836».partCoprime`, `Papers.«arxiv-2410.03836».squarefreeDivisorCount`,
  `Papers.«arxiv-2410.03836».totientRatio`
- `Papers.«arxiv-2410.03836».IsPrimitive`, `Papers.«arxiv-2410.03836».IsRPrimitive`,
  `Papers.«arxiv-2410.03836».IsEFree`, `Papers.«arxiv-2410.03836».IsRFFree`
- `Papers.«arxiv-2410.03836».extMulChar`, `Papers.«arxiv-2410.03836».mulCharsOfOrder`,
  `Papers.«arxiv-2410.03836».eFreeCharFun`, `Papers.«arxiv-2410.03836».rfFreeCharFun`
- `Papers.«arxiv-2410.03836».exists_isPrimitive_pow_eq_iff_isRPrimitive`,
  `Papers.«arxiv-2410.03836».isPrimitive_iff_isEFree`,
  `Papers.«arxiv-2410.03836».isRPrimitive_iff_isRFFree`

## Source correspondence

`main.tex` (`arXiv:2410.03836v1`, Sections 1 and 2):
- Section 1: `IsPrimitive`, `IsRPrimitive`, `exists_isPrimitive_pow_eq_iff_isRPrimitive`.
- Section 2: `partCoprime`, `extMulChar`, `IsEFree`, `isPrimitive_iff_isEFree`, `eFreeCharFun`,
  `totientRatio`, `IsRFFree`, `isRPrimitive_iff_isRFFree`, `rfFreeCharFun`,
  `squarefreeDivisorCount`.
-/

@[expose] public section

open Finset ArithmeticFunction
open scoped BigOperators

namespace Papers.arxiv_2410_03836

/-! ### 1. Arithmetic helpers: `partCoprime`, `squarefreeDivisorCount`, and `totientRatio` -/

/-- For natural numbers $a$ and $b$, $a_{(b)} = a / \gcd(a, b)$. -/
def partCoprime (a b : ℕ) : ℕ := a / Nat.gcd a b

lemma partCoprime_def (a b : ℕ) : partCoprime a b = a / Nat.gcd a b := rfl

@[simp]
lemma partCoprime_one_right (a : ℕ) : partCoprime a 1 = a := by
  simp [partCoprime]

@[simp]
lemma partCoprime_self (a : ℕ) : partCoprime a a = if a = 0 then 0 else 1 := by
  unfold partCoprime
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · simp [ha, Nat.div_self (Nat.pos_of_ne_zero ha)]

lemma partCoprime_pos {a : ℕ} (ha : 0 < a) (b : ℕ) : 0 < partCoprime a b := by
  unfold partCoprime
  exact Nat.div_pos (Nat.le_of_dvd ha (Nat.gcd_dvd_left a b))
    (Nat.gcd_pos_of_pos_left b ha)

lemma partCoprime_dvd_left (a b : ℕ) : partCoprime a b ∣ a :=
  Nat.div_dvd_of_dvd (Nat.gcd_dvd_left a b)

lemma partCoprime_mul_gcd (a b : ℕ) : partCoprime a b * Nat.gcd a b = a :=
  Nat.div_mul_cancel (Nat.gcd_dvd_left a b)

lemma partCoprime_eq_one_iff_dvd {a b : ℕ} (ha : 0 < a) : partCoprime a b = 1 ↔ a ∣ b := by
  unfold partCoprime
  constructor
  · intro h
    have h1 : Nat.gcd a b = a := by
      have hmul := Nat.div_mul_cancel (Nat.gcd_dvd_left a b)
      rw [h, one_mul] at hmul
      exact hmul
    exact h1 ▸ Nat.gcd_dvd_right a b
  · intro hab
    rw [Nat.gcd_eq_left hab, Nat.div_self ha]

lemma gcd_primePow_eq {p k r : ℕ} (hp : p.Prime) (hr : 0 < r) :
    Nat.gcd (p ^ k) r = p ^ min k (r.factorization p) := by
  apply Nat.dvd_antisymm
  · have hdvd1 : Nat.gcd (p ^ k) r ∣ p ^ k := Nat.gcd_dvd_left _ _
    obtain ⟨j, hjk, heq⟩ := (Nat.dvd_prime_pow hp).mp hdvd1
    rw [heq]
    refine Nat.pow_dvd_pow p (le_min hjk ?_)
    have hjr : p ^ j ∣ r := heq ▸ Nat.gcd_dvd_right _ _
    exact (hp.pow_dvd_iff_le_factorization hr.ne').mp hjr
  · refine Nat.dvd_gcd (Nat.pow_dvd_pow p (min_le_left k _)) ?_
    exact (Nat.pow_dvd_pow p (min_le_right k _)).trans (Nat.ordProj_dvd r p)

/-- The number $W(n) = 2^{\omega(n)}$ of positive square-free divisors of $n$. -/
def squarefreeDivisorCount (n : ℕ) : ℕ := 2 ^ n.primeFactors.card

lemma squarefreeDivisorCount_def (n : ℕ) :
    squarefreeDivisorCount n = 2 ^ n.primeFactors.card := rfl

@[simp]
lemma squarefreeDivisorCount_one : squarefreeDivisorCount 1 = 1 := by
  simp [squarefreeDivisorCount]

lemma squarefreeDivisorCount_pos (n : ℕ) : 0 < squarefreeDivisorCount n :=
  pow_pos (by decide) _

lemma squarefreeDivisorCount_primePow {p k : ℕ} (hp : p.Prime) (hk : 0 < k) :
    squarefreeDivisorCount (p ^ k) = 2 := by
  simp [squarefreeDivisorCount, Nat.primeFactors_pow p hk.ne', hp.primeFactors]

lemma squarefreeDivisorCount_mul_of_coprime {m n : ℕ} (h : Nat.Coprime m n) :
    squarefreeDivisorCount (m * n) = squarefreeDivisorCount m * squarefreeDivisorCount n := by
  rcases eq_or_ne m 0 with rfl | hm
  · rw [Nat.coprime_zero_left] at h; subst h; simp
  · rcases eq_or_ne n 0 with rfl | hn
    · rw [Nat.coprime_zero_right] at h; subst h; simp
    · simp [squarefreeDivisorCount, Nat.primeFactors_mul hm hn,
        Finset.card_union_of_disjoint (Nat.Coprime.disjoint_primeFactors h), pow_add]

lemma squarefreeDivisorCount_dvd_le {m n : ℕ} (hmn : m ∣ n) (hn : n ≠ 0) :
    squarefreeDivisorCount m ≤ squarefreeDivisorCount n := by
  apply Nat.pow_le_pow_right (by decide)
  exact Finset.card_le_card (Nat.primeFactors_mono hmn hn)

/-- For every positive integer $n$, $W(n) = 2^{\omega(n)}$ equals the number of positive
square-free divisors of $n$. -/
theorem squarefreeDivisorCount_eq_card_divisors_filter_squarefree {n : ℕ} (hn : 0 < n) :
    squarefreeDivisorCount n = (n.divisors.filter Squarefree).card := by
  rw [squarefreeDivisorCount, ← Finset.card_powerset]
  refine Finset.card_bij (fun T _ ↦ ∏ p ∈ T, p) ?_ ?_ ?_
  · intro T hT
    have hT_sub := Finset.mem_powerset.mp hT
    have hsq : Squarefree (∏ p ∈ T, p) := by
      suffices hgen : ∀ S ⊆ n.primeFactors, Squarefree (∏ p ∈ S, p) from hgen T hT_sub
      intro S
      induction S using Finset.induction with
      | empty => intro _; simp
      | insert p S hpnot ih =>
        intro hS
        rw [Finset.prod_insert hpnot]
        have hp_p := Nat.prime_of_mem_primeFactors (hS (Finset.mem_insert_self p S))
        have hcop : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq ↦
          (Nat.coprime_primes hp_p (Nat.prime_of_mem_primeFactors
            (hS (Finset.mem_insert_of_mem hq)))).mpr (fun h ↦ hpnot (h ▸ hq))
        exact (Nat.squarefree_mul hcop).mpr ⟨hp_p.squarefree,
          ih (fun q hq ↦ hS (Finset.mem_insert_of_mem hq))⟩
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Finset.prod_primes_dvd _
      (fun p hp ↦ (Nat.prime_of_mem_primeFactors (hT_sub hp)).prime)
      (fun p hp ↦ Nat.dvd_of_mem_primeFactors (hT_sub hp)), hn.ne'⟩, hsq⟩
  · intro T₁ hT₁ T₂ hT₂ heq
    have h1 := Finset.mem_powerset.mp hT₁
    have h2 := Finset.mem_powerset.mp hT₂
    have hmem_of_dvd : ∀ {p : ℕ} {S : Finset ℕ}, Nat.Prime p →
        (∀ q ∈ S, Nat.Prime q) → p ∣ ∏ q ∈ S, q → p ∈ S := by
      intro p S hp_p hS hdvd
      induction S using Finset.induction with
      | empty => simp only [Finset.prod_empty] at hdvd; exact absurd hdvd hp_p.not_dvd_one
      | insert q S hqnot ih =>
        rw [Finset.prod_insert hqnot] at hdvd
        rcases hp_p.dvd_mul.mp hdvd with hpq | hpS
        · rw [(Nat.prime_dvd_prime_iff_eq hp_p (hS q (Finset.mem_insert_self q S))).mp hpq]
          exact Finset.mem_insert_self q S
        · exact Finset.mem_insert_of_mem (ih (fun r hr ↦ hS r (Finset.mem_insert_of_mem hr)) hpS)
    ext p
    constructor
    · intro hp
      exact hmem_of_dvd (Nat.prime_of_mem_primeFactors (h1 hp))
        (fun q hq ↦ Nat.prime_of_mem_primeFactors (h2 hq))
        (heq ▸ Finset.dvd_prod_of_mem _ hp)
    · intro hp
      exact hmem_of_dvd (Nat.prime_of_mem_primeFactors (h2 hp))
        (fun q hq ↦ Nat.prime_of_mem_primeFactors (h1 hq))
        (heq.symm ▸ Finset.dvd_prod_of_mem _ hp)
  · intro s hs
    obtain ⟨hs_div, hsq⟩ := Finset.mem_filter.mp hs
    have hs_dvd := (Nat.mem_divisors.mp hs_div).1
    exact ⟨s.primeFactors, Finset.mem_powerset.mpr (Nat.primeFactors_mono hs_dvd hn.ne'),
      Nat.prod_primeFactors_of_squarefree hsq⟩

/-- The totient ratio $\theta(n) = \phi(n) / n \in \mathbb{Q}$. -/
def totientRatio (n : ℕ) : ℚ := (Nat.totient n : ℚ) / (n : ℚ)

lemma totientRatio_def (n : ℕ) : totientRatio n = (Nat.totient n : ℚ) / (n : ℚ) := rfl

@[simp]
lemma totientRatio_one : totientRatio 1 = 1 := by
  simp [totientRatio]

lemma totientRatio_pos {n : ℕ} (hn : 0 < n) : 0 < totientRatio n := by
  unfold totientRatio
  exact div_pos (Nat.cast_pos.mpr (Nat.totient_pos.mpr hn)) (Nat.cast_pos.mpr hn)

lemma totientRatio_le_one (n : ℕ) : totientRatio n ≤ 1 := by
  unfold totientRatio
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · rw [div_le_one (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn))]
    exact Nat.cast_le.mpr (Nat.totient_le n)

lemma totientRatio_mul_of_coprime {m n : ℕ} (h : Nat.Coprime m n) :
    totientRatio (m * n) = totientRatio m * totientRatio n := by
  unfold totientRatio
  rw [Nat.totient_mul h, Nat.cast_mul, Nat.cast_mul, div_mul_div_comm]

lemma inv_totientRatio_le_squarefreeDivisorCount {n : ℕ} (hn : 0 < n) :
    (totientRatio n)⁻¹ ≤ (squarefreeDivisorCount n : ℚ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h1 : n = 1
    · subst h1; simp
    · obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd h1
      set k := n.factorization p
      have hk_pos : 0 < k := hp.factorization_pos_of_dvd hn.ne' hpn
      have hpk_dvd : p ^ k ∣ n := Nat.ordProj_dvd n p
      set m := n / p ^ k
      have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hpk_dvd) (pow_pos hp.pos k)
      have hnm : n = p ^ k * m := (Nat.mul_div_cancel' hpk_dvd).symm
      have hcop : Nat.Coprime (p ^ k) m := (Nat.coprime_ordCompl hp hn.ne').pow_left k
      have hm_lt : m < n := by
        rw [hnm]
        exact lt_mul_of_one_lt_left hm_pos (one_lt_pow₀ hp.one_lt hk_pos.ne')
      rw [hnm, totientRatio_mul_of_coprime hcop, mul_inv,
        squarefreeDivisorCount_mul_of_coprime hcop, Nat.cast_mul]
      have hpk_bound : (totientRatio (p ^ k))⁻¹ ≤ (squarefreeDivisorCount (p ^ k) : ℚ) := by
        rw [squarefreeDivisorCount_primePow hp hk_pos, totientRatio,
          Nat.totient_prime_pow hp hk_pos, inv_div]
        have hpow_eq : ((p ^ k : ℕ) : ℚ) = ((p ^ (k - 1) : ℕ) : ℚ) * (p : ℚ) := by
          rw [← Nat.cast_mul, ← pow_succ, Nat.sub_add_cancel hk_pos]
        rw [Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_one, hpow_eq,
          mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (pow_ne_zero _ hp.ne_zero))]
        have hp_ge : (2 : ℚ) ≤ p := by exact_mod_cast hp.two_le
        rw [div_le_iff₀ (by linarith)]
        push_cast
        linarith
      exact mul_le_mul hpk_bound (ih m hm_lt hm_pos) (inv_nonneg.mpr (totientRatio_pos hm_pos).le)
        (Nat.cast_nonneg _)

/-! ### 2. Primitive, $r$-primitive, $e$-free, and $(R, r)$-free elements -/

section FiniteFieldElements

variable {F : Type*} [Field F] [Fintype F]

private lemma zpow_toNat_mod_eq {G : Type*} [Group G] (g : G) {q1 : ℕ} (hq1 : 0 < q1)
    (hord : orderOf g = q1) (k : ℤ) :
    g ^ (k % (q1 : ℤ)).toNat = g ^ k := by
  rw [← zpow_natCast, Int.toNat_of_nonneg (Int.emod_nonneg k (Nat.cast_ne_zero.mpr hq1.ne')),
    ← hord, zpow_mod_orderOf]

/-- An element $\alpha \in \mathbb{F}_q$ is *primitive* if it generates $\mathbb{F}_q^*$, i.e., has
multiplicative order $q - 1$. -/
def IsPrimitive (α : F) : Prop :=
  IsPrimitiveRoot α (Fintype.card F - 1)

lemma isPrimitive_iff {α : F} :
    IsPrimitive α ↔ IsPrimitiveRoot α (Fintype.card F - 1) := Iff.rfl

lemma IsPrimitive.ne_zero {α : F} (hα : IsPrimitive α) : α ≠ 0 :=
  IsPrimitiveRoot.ne_zero hα (by have : 1 < Fintype.card F := Fintype.one_lt_card; omega)

lemma IsPrimitive.orderOf_units {α : F} (hα : IsPrimitive α) :
    orderOf (Units.mk0 α hα.ne_zero) = Fintype.card F - 1 := by
  have hunit : IsPrimitiveRoot (Units.mk0 α hα.ne_zero) (Fintype.card F - 1) :=
    IsPrimitiveRoot.coe_units_iff.mp hα
  exact hunit.eq_orderOf.symm

/-- For a positive divisor $r$ of $q - 1$, an element $\alpha \in \mathbb{F}_q$ is *$r$-primitive*
if its multiplicative order is $(q - 1) / r$. -/
def IsRPrimitive (r : ℕ) (α : F) : Prop :=
  0 < r ∧ r ∣ Fintype.card F - 1 ∧ IsPrimitiveRoot α ((Fintype.card F - 1) / r)

lemma isRPrimitive_one_iff {α : F} : IsRPrimitive 1 α ↔ IsPrimitive α := by
  simp [IsRPrimitive, IsPrimitive]

lemma IsRPrimitive.ne_zero {r : ℕ} {α : F} (hα : IsRPrimitive r α) : α ≠ 0 := by
  obtain ⟨hr_pos, hr_dvd, hprim⟩ := hα
  have hq : 0 < Fintype.card F - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  have hd_pos : 0 < (Fintype.card F - 1) / r :=
    Nat.div_pos (Nat.le_of_dvd hq hr_dvd) hr_pos
  exact hprim.ne_zero hd_pos.ne'

/-- An element $\alpha \in \mathbb{F}_q^*$ is *$e$-free* (for $e \mid q - 1$) if $\alpha = \beta^d$
for $\beta \in \mathbb{F}_q$ and $d \mid e$ forces $d = 1$. -/
def IsEFree (e : ℕ) (α : F) : Prop :=
  α ≠ 0 ∧ e ∣ Fintype.card F - 1 ∧ ∀ β : F, ∀ d : ℕ, d ∣ e → 1 < d → β ^ d ≠ α

/-- For $r \mid q - 1$ ($r > 0$) and $R \mid (q - 1)/r$, an element $\alpha \in \mathbb{F}_q^*$ is
*$(R, r)$-free* if $\alpha$ lies in the subgroup $C_r$ of $r$-th powers in $\mathbb{F}_q^*$ and is
not an $s$-th power in $C_r$ for any divisor $s \mid R$ with $s > 1$. -/
def IsRFFree (R r : ℕ) (α : F) : Prop :=
  0 < r ∧ r ∣ Fintype.card F - 1 ∧ R ∣ (Fintype.card F - 1) / r ∧
    (∃ γ : F, γ ≠ 0 ∧ γ ^ r = α) ∧
    ∀ γ : F, ∀ s : ℕ, γ ≠ 0 → s ∣ R → 1 < s → (γ ^ r) ^ s ≠ α

/-- An element $w \in \mathbb{F}_q$ is $r$-primitive if and only if $w = \gamma^r$ for some
primitive element $\gamma \in \mathbb{F}_q$. -/
theorem exists_isPrimitive_pow_eq_iff_isRPrimitive {r : ℕ} (hr_pos : 0 < r)
    (hr_dvd : r ∣ Fintype.card F - 1) (w : F) :
    (∃ γ : F, IsPrimitive γ ∧ γ ^ r = w) ↔ IsRPrimitive r w := by
  classical
  set q1 := Fintype.card F - 1
  have hq1_pos : 0 < q1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  set m := q1 / r
  have hrm : r * m = q1 := Nat.mul_div_cancel' hr_dvd
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hq1_pos hr_dvd) hr_pos
  constructor
  · rintro ⟨γ, hγ, rfl⟩
    exact ⟨hr_pos, hr_dvd, hγ.pow hq1_pos hrm.symm⟩
  · rintro ⟨_, _, hw⟩
    have hw_ne : w ≠ 0 := IsRPrimitive.ne_zero ⟨hr_pos, hr_dvd, hw⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hg_ord : orderOf g = q1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
    have hg_prim : IsPrimitive (g : F) :=
      IsPrimitiveRoot.iff_orderOf.mpr (by rw [orderOf_units, hg_ord])
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 w hw_ne))
    set a := (k % (q1 : ℤ)).toNat
    have hk_nat : g ^ a = Units.mk0 w hw_ne := (zpow_toNat_mod_eq g hq1_pos hg_ord k).trans hk
    have ha_ord : q1 / Nat.gcd q1 a = m := by
      have hord_ga : orderOf (g ^ a) = m := by
        rw [hk_nat]
        exact (IsPrimitiveRoot.coe_units_iff.mp hw).eq_orderOf.symm
      rwa [orderOf_pow, hg_ord] at hord_ga
    have hgcd_eq_r : Nat.gcd q1 a = r := by
      have hmul : (q1 / Nat.gcd q1 a) * Nat.gcd q1 a = q1 :=
        Nat.div_mul_cancel (Nat.gcd_dvd_left q1 a)
      rw [ha_ord, ← hrm] at hmul
      have hmul' : m * Nat.gcd q1 a = m * r := by
        rw [← hrm]
        exact hmul.trans (mul_comm r m)
      exact mul_left_cancel₀ hm_pos.ne' hmul'
    obtain ⟨b, hb⟩ : r ∣ a := hgcd_eq_r ▸ Nat.gcd_dvd_right q1 a
    have hcop_mb : Nat.Coprime m b := by
      have h1 : Nat.gcd (r * m) (r * b) = r := by rwa [hrm, ← hb]
      rw [Nat.gcd_mul_left] at h1
      exact Nat.coprime_iff_gcd_eq_one.mpr (mul_left_cancel₀ hr_pos.ne' (by simpa using h1))
    let P := q1.primeFactors.filter (fun p ↦ ¬ p ∣ m)
    let M := ∏ p ∈ P, p
    have hcop_mM : Nat.Coprime m M := by
      refine Nat.coprime_prod_right_iff.mpr fun p hp ↦ ?_
      have hp_mem := Finset.mem_filter.mp hp
      exact ((Nat.prime_of_mem_primeFactors hp_mem.1).coprime_iff_not_dvd.mpr hp_mem.2).symm
    obtain ⟨c, hc_mod_m, hc_mod_M⟩ := Nat.chineseRemainder hcop_mM b 1
    have hcop_q1c : Nat.Coprime q1 c := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hne
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hne
      have hp_q1 : p ∣ q1 := hpdvd.trans (Nat.gcd_dvd_left _ _)
      have hp_c : p ∣ c := hpdvd.trans (Nat.gcd_dvd_right _ _)
      by_cases hpm : p ∣ m
      · have hmod_p : c % p = b % p := hc_mod_m.of_dvd hpm
        rw [Nat.mod_eq_zero_of_dvd hp_c] at hmod_p
        have hpb : p ∣ b := Nat.dvd_of_mod_eq_zero hmod_p.symm
        exact hp.not_dvd_one (hcop_mb.gcd_eq_one ▸ Nat.dvd_gcd hpm hpb)
      · have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr
          ⟨hp, hp_q1, hq1_pos.ne'⟩, hpm⟩
        have hpM : p ∣ M := Finset.dvd_prod_of_mem _ hpP
        have hmod_p : c % p = 1 % p := hc_mod_M.of_dvd hpM
        rw [Nat.mod_eq_zero_of_dvd hp_c] at hmod_p
        have hp1 : p ∣ 1 := Nat.dvd_of_mod_eq_zero hmod_p.symm
        exact hp.not_dvd_one hp1
    refine ⟨((g ^ c : Fˣ) : F), ?_, ?_⟩
    · have hprim_gc : IsPrimitiveRoot (g ^ c) q1 :=
        (IsPrimitiveRoot.coe_units_iff.mp hg_prim).pow_of_coprime c hcop_q1c.symm
      exact IsPrimitiveRoot.coe_units_iff.mpr hprim_gc
    · have hrc_mod : r * c ≡ a [MOD q1] := by
        rw [← hrm, hb]
        exact hc_mod_m.mul_left' r
      have hpow_eq : (g ^ c) ^ r = g ^ a := by
        rw [← pow_mul, mul_comm c r, ← pow_mod_orderOf g (r * c), ← pow_mod_orderOf g a, hg_ord]
        exact congrArg (g ^ ·) hrc_mod
      rw [← Units.val_pow_eq_pow_val, hpow_eq, hk_nat, Units.val_mk0]

/-- An element $\alpha \in \mathbb{F}_q$ is primitive if and only if it is $(q - 1)$-free. -/
theorem isPrimitive_iff_isEFree (α : F) :
    IsPrimitive α ↔ IsEFree (Fintype.card F - 1) α := by
  classical
  set q1 := Fintype.card F - 1
  have hq1_pos : 0 < q1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  constructor
  · intro hα
    refine ⟨hα.ne_zero, dvd_rfl, fun β d hd hd1 hpow ↦ ?_⟩
    have hβ0 : β ≠ 0 := fun h0 ↦ by
      rw [h0, zero_pow (by omega)] at hpow
      exact hα.ne_zero hpow.symm
    have hu_pow : (Units.mk0 α hα.ne_zero) ^ (q1 / d) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, ← hpow, ← pow_mul,
        Nat.mul_div_cancel' hd]
      have hcard := pow_card_eq_one (x := Units.mk0 β hβ0)
      rw [Fintype.card_units] at hcard
      exact congrArg Units.val hcard
    have hord_eq : orderOf (Units.mk0 α hα.ne_zero) = q1 := hα.orderOf_units
    have hdvd0 : orderOf (Units.mk0 α hα.ne_zero) ∣ q1 / d := orderOf_dvd_of_pow_eq_one hu_pow
    have hdvd : q1 ∣ q1 / d := hord_eq ▸ hdvd0
    have hlt : q1 / d < q1 := Nat.div_lt_self hq1_pos hd1
    have hpos : 0 < q1 / d := Nat.div_pos (Nat.le_of_dvd hq1_pos hd) (by omega)
    exact Nat.not_dvd_of_pos_of_lt hpos hlt hdvd
  · rintro ⟨hα0, _, hfree⟩
    set u := Units.mk0 α hα0
    have hord_dvd : orderOf u ∣ q1 := by
      have hcard := orderOf_dvd_card (x := u)
      rwa [Fintype.card_units] at hcard
    set d := q1 / orderOf u
    have hd_dvd : d ∣ q1 := Nat.div_dvd_of_dvd hord_dvd
    have hd_mul : orderOf u * d = q1 := Nat.mul_div_cancel' hord_dvd
    have hd_le : d ≤ 1 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
      have hg_ord : orderOf g = q1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u)
      set a := (k % (q1 : ℤ)).toNat
      have ha : g ^ a = u := (zpow_toNat_mod_eq g hq1_pos hg_ord k).trans hk
      have h1 : g ^ (a * orderOf u) = 1 := by
        rw [pow_mul, ha, pow_orderOf_eq_one]
      have hq1_dvd : q1 ∣ a * orderOf u := by
        rw [← hg_ord]; exact orderOf_dvd_of_pow_eq_one h1
      rw [← hd_mul, mul_comm (orderOf u) d] at hq1_dvd
      have hda : d ∣ a := (Nat.mul_dvd_mul_iff_right (orderOf_pos u)).mp hq1_dvd
      obtain ⟨b, hb⟩ := hda
      refine hfree ((g ^ b : Fˣ) : F) d hd_dvd hgt ?_
      rw [← Units.val_pow_eq_pow_val, ← pow_mul, mul_comm b d, ← hb, ha, Units.val_mk0]
    have hd1 : d = 1 := by
      have hd_pos : 0 < d := Nat.div_pos (Nat.le_of_dvd hq1_pos hord_dvd) (orderOf_pos u)
      omega
    rw [hd1, mul_one] at hd_mul
    exact IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hd_mul)

/-- For $r \mid q - 1$ ($r > 0$), $\alpha \in \mathbb{F}_q$ is $r$-primitive if and only if
$\alpha$ is $((q - 1)/r, r)$-free. -/
theorem isRPrimitive_iff_isRFFree {r : ℕ} (hr_pos : 0 < r) (hr_dvd : r ∣ Fintype.card F - 1)
    (α : F) :
    IsRPrimitive r α ↔ IsRFFree ((Fintype.card F - 1) / r) r α := by
  classical
  set q1 := Fintype.card F - 1
  have hq1_pos : 0 < q1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  set R := q1 / r
  have hrR : r * R = q1 := Nat.mul_div_cancel' hr_dvd
  have hR_pos : 0 < R := Nat.div_pos (Nat.le_of_dvd hq1_pos hr_dvd) hr_pos
  constructor
  · intro hα
    obtain ⟨γ, hγ_prim, hγ_pow⟩ :=
      (exists_isPrimitive_pow_eq_iff_isRPrimitive hr_pos hr_dvd α).mpr hα
    refine ⟨hr_pos, hr_dvd, dvd_rfl, ⟨γ, hγ_prim.ne_zero, hγ_pow⟩, fun δ s hδ0 hs hs1 hpow ↦ ?_⟩
    have hα0 : α ≠ 0 := hα.ne_zero
    have hu_pow : (Units.mk0 α hα0) ^ (R / s) = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, ← hpow, ← pow_mul,
        Nat.mul_div_cancel' hs, ← pow_mul, hrR]
      have hcard := pow_card_eq_one (x := Units.mk0 δ hδ0)
      rw [Fintype.card_units] at hcard
      exact congrArg Units.val hcard
    have hord_α : orderOf (Units.mk0 α hα0) = R :=
      (IsPrimitiveRoot.coe_units_iff.mp hα.2.2).eq_orderOf.symm
    have hdvd0 : orderOf (Units.mk0 α hα0) ∣ R / s := orderOf_dvd_of_pow_eq_one hu_pow
    have hdvd : R ∣ R / s := hord_α ▸ hdvd0
    exact Nat.not_dvd_of_pos_of_lt (Nat.div_pos (Nat.le_of_dvd hR_pos hs) (by omega))
      (Nat.div_lt_self hR_pos hs1) hdvd
  · rintro ⟨_, _, _, ⟨γ, hγ0, hγ_pow⟩, hfree⟩
    have hα0 : α ≠ 0 := fun h0 ↦ pow_ne_zero r hγ0 (hγ_pow.trans h0)
    set u := Units.mk0 α hα0
    have huR : u ^ R = 1 := by
      apply Units.ext
      rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_one, ← hγ_pow, ← pow_mul, hrR]
      have hcard := pow_card_eq_one (x := Units.mk0 γ hγ0)
      rw [Fintype.card_units] at hcard
      exact congrArg Units.val hcard
    have hord_dvd : orderOf u ∣ R := orderOf_dvd_of_pow_eq_one huR
    set s := R / orderOf u
    have hs_dvd : s ∣ R := Nat.div_dvd_of_dvd hord_dvd
    have hs_mul : orderOf u * s = R := Nat.mul_div_cancel' hord_dvd
    have hs_le : s ≤ 1 := by
      by_contra hgt
      push Not at hgt
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
      have hg_ord : orderOf g = q1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units]
      obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 γ hγ0))
      set a := (k % (q1 : ℤ)).toNat
      have ha : g ^ a = Units.mk0 γ hγ0 := (zpow_toNat_mod_eq g hq1_pos hg_ord k).trans hk
      have ha_val : (g ^ a : F) = γ := congrArg Units.val ha
      have hu_eq : u = g ^ (r * a) := by
        apply Units.ext
        rw [Units.val_mk0, ← hγ_pow, ← ha_val, Units.val_pow_eq_pow_val, ← pow_mul,
          mul_comm a r]
      have h1 : g ^ (r * a * orderOf u) = 1 := by
        rw [pow_mul, ← hu_eq, pow_orderOf_eq_one]
      have hq1_dvd : q1 ∣ r * a * orderOf u := by
        rw [← hg_ord]; exact orderOf_dvd_of_pow_eq_one h1
      rw [← hrR, ← hs_mul, mul_comm (orderOf u) s, ← mul_assoc] at hq1_dvd
      have h1_dvd : r * s ∣ r * a := (Nat.mul_dvd_mul_iff_right (orderOf_pos u)).mp hq1_dvd
      have hsa : s ∣ a := (Nat.mul_dvd_mul_iff_left hr_pos).mp h1_dvd
      obtain ⟨b, hb⟩ := hsa
      refine hfree ((g ^ b : Fˣ) : F) s (Units.ne_zero _) hs_dvd hgt ?_
      rw [← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val, ← pow_mul, ← pow_mul]
      have hα_val : (u : F) = α := rfl
      rw [← hα_val, hu_eq]
      congr 2
      calc b * (r * s) = r * (s * b) := by ring
        _ = r * a := by rw [← hb]
    have hs1 : s = 1 := by
      have hs_pos : 0 < s := Nat.div_pos (Nat.le_of_dvd hR_pos hord_dvd) (orderOf_pos u)
      omega
    rw [hs1, mul_one] at hs_mul
    exact ⟨hr_pos, hr_dvd,
      IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hs_mul)⟩

end FiniteFieldElements

/-! ### 3. Extended multiplicative characters and indicator functions $\rho_e$,
$\mathbb{I}_{R, r}$ -/

section ExtendedCharacters

variable {F : Type*} [Field F]

/-- The paper's zero-extension of a multiplicative character $\chi \in \widehat{\mathbb{F}_q}$:
$\chi(0) = 1$ if $\chi$ is the trivial character and $\chi(0) = 0$ otherwise. -/
noncomputable def extMulChar (χ : MulChar F ℂ) (x : F) : ℂ :=
  let _ := Classical.decEq (MulChar F ℂ)
  if χ = 1 then 1 else χ x

lemma extMulChar_apply_of_ne_zero (χ : MulChar F ℂ) {x : F} (hx : x ≠ 0) :
    extMulChar χ x = χ x := by
  classical
  unfold extMulChar
  split_ifs with h1
  · subst h1
    rw [MulChar.one_apply (isUnit_iff_ne_zero.mpr hx)]
  · rfl

@[simp]
lemma extMulChar_one (x : F) : extMulChar (1 : MulChar F ℂ) x = 1 := by
  classical
  simp [extMulChar]

lemma extMulChar_zero_of_ne_one {χ : MulChar F ℂ} (hχ : χ ≠ 1) : extMulChar χ 0 = 0 := by
  classical
  simp [extMulChar, hχ, MulChar.map_zero]

/-- The finite set of multiplicative characters of $\mathbb{F}_q$ of exact order $s$. -/
noncomputable def mulCharsOfOrder [Fintype F] (s : ℕ) : Finset (MulChar F ℂ) :=
  let _ : Fintype (MulChar F ℂ) := Fintype.ofFinite (MulChar F ℂ)
  Finset.univ.filter fun χ : MulChar F ℂ ↦ orderOf χ = s

lemma mem_mulCharsOfOrder [Fintype F] {s : ℕ} {χ : MulChar F ℂ} :
    χ ∈ mulCharsOfOrder (F := F) s ↔ orderOf χ = s := by
  unfold mulCharsOfOrder
  simp

lemma mulCharsOfOrder_one [Fintype F] :
    mulCharsOfOrder (F := F) 1 = {1} := by
  ext χ
  rw [mem_mulCharsOfOrder, Finset.mem_singleton, orderOf_eq_one_iff]

/-- Characteristic weight $\rho_e(\alpha)$ for $e$-free elements of $\mathbb{F}_q^*$. -/
noncomputable def eFreeCharFun [Fintype F] (e : ℕ) (α : F) : ℂ :=
  (totientRatio e : ℂ) * ∑ s ∈ e.divisors,
    ((ArithmeticFunction.moebius s : ℂ) / (Nat.totient s : ℂ)) *
      ∑ χ ∈ mulCharsOfOrder s, extMulChar χ α

lemma eFreeCharFun_def [Fintype F] (e : ℕ) (α : F) :
    eFreeCharFun e α =
      (totientRatio e : ℂ) * ∑ s ∈ e.divisors,
        ((ArithmeticFunction.moebius s : ℂ) / (Nat.totient s : ℂ)) *
          ∑ χ ∈ mulCharsOfOrder s, extMulChar χ α := rfl

/-- Characteristic weight $\mathbb{I}_{R, r}(\alpha)$ for $(R, r)$-free elements of
$\mathbb{F}_q^*$. -/
noncomputable def rfFreeCharFun [Fintype F] (R r : ℕ) (α : F) : ℂ :=
  ((totientRatio R : ℂ) / (r : ℂ)) * ∑ d ∈ (R * r).divisors,
    ((ArithmeticFunction.moebius (partCoprime d r) : ℂ) /
      (Nat.totient (partCoprime d r) : ℂ)) *
      ∑ χ ∈ mulCharsOfOrder d, extMulChar χ α

lemma rfFreeCharFun_def [Fintype F] (R r : ℕ) (α : F) :
    rfFreeCharFun R r α =
      ((totientRatio R : ℂ) / (r : ℂ)) * ∑ d ∈ (R * r).divisors,
        ((ArithmeticFunction.moebius (partCoprime d r) : ℂ) /
          (Nat.totient (partCoprime d r) : ℂ)) *
          ∑ χ ∈ mulCharsOfOrder d, extMulChar χ α := rfl

end ExtendedCharacters

end Papers.arxiv_2410_03836
