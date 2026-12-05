module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   José Joaquín Bernal, "Generalized Reed-Muller codes: A new construction of information sets",
   arXiv:2401.16911 (v1), https://arxiv.org/abs/2401.16911. Original paper copyright (c) 2024
   José Joaquín Bernal, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md. -/

public import Papers.arxiv_2401_16911.GRM.AffineCode
public import Papers.arxiv_2401_16911.CyclotomicWeight.Basic
public import TauCeti.InformationTheory.Coding.EuclideanDual

/-!
# Generalized Reed-Muller Codes and Euclidean Duality

Formalization of Definition 15 (`\label{defRM}`) and Remarks 16 (`main.tex` lines 311–326) of
José Joaquín Bernal, *"Generalized Reed-Muller codes: A new construction of information sets"*
(`arXiv:2401.16911v1`):

* `puncturedGRMDefiningSet`, `grmDefiningSet`, `puncturedGRMCode`, and `grmCode` ($R_q^*(\rho, m)$
  and $R_q(\rho, m)$ via `extendedCodeOfDefiningSet`), matching `TauCeti.parityExtension` for all
  $\rho < m(q - 1)$, whereas at the upper boundary $m(q - 1) \le \rho$ the code equals `⊤`
  (`grmCode_eq_top_of_le`) and is not extended cyclic (`not_isExtendedCyclicCode_grmCode_of_le`).
* Exact Euclidean duality $R_q(\rho, m)^\perp = R_q(m(q - 1) - \rho - 1, m)$
  (`euclideanDual_grmCode`, `euclideanDual_grmCode_one`, `euclideanDual_grmCode_two`).

## Main declarations

* `Papers.«arxiv-2401.16911».puncturedGRMDefiningSet`, `Papers.«arxiv-2401.16911».grmDefiningSet`,
  `Papers.«arxiv-2401.16911».puncturedGRMCode`, `Papers.«arxiv-2401.16911».grmCode`.
* `Papers.«arxiv-2401.16911».grmCode_eq_parityExtension_puncturedGRMCode`,
  `Papers.«arxiv-2401.16911».grmCode_eq_top_of_le`,
  `Papers.«arxiv-2401.16911».isExtendedCyclicCode_grmCode`,
  `Papers.«arxiv-2401.16911».not_isExtendedCyclicCode_grmCode_of_le`.
* `Papers.«arxiv-2401.16911».coprime_pow_sub_one`,
  `Papers.«arxiv-2401.16911».euclideanDual_grmCode`,
  `Papers.«arxiv-2401.16911».euclideanDual_grmCode_one`,
  `Papers.«arxiv-2401.16911».euclideanDual_grmCode_two`.

## Source correspondence

* `main.tex`: Definition 15 (`\label{defRM}`, lines 311–319) and
  Remarks 16 (lines 320–325).

## Formalization Notes

* Definition 15 (`main.tex` line 311) states $0 < \rho \le m(q - 1)$, whereas at $\rho = m(q - 1)$
  the defining set $\{0 \le j < q^m - 1 \mid \mathrm{wt}_q(j) < m(q - 1) - \rho\}$ is empty and
  `grmCode` equals the full ambient space `⊤` (so it is not an extended cyclic code); see
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2401_16911

open Finset

/-! ### 1. Defining sets and codes $R_q^*(\rho, m)$ and $R_q(\rho, m)$ -/

section GRMDefs

variable {F E : Type*}

/-- The defining set $D(R_q^*(\rho, m)) = \{0 < i < q^m - 1 \mid \mathrm{wt}_q(i) < m(q - 1) -
\rho\}$ of the punctured Generalized Reed-Muller code $R_q^*(\rho, m)$. -/
def puncturedGRMDefiningSet (q m ρ : ℕ) [NeZero (q ^ m - 1)] : Finset (ZMod (q ^ m - 1)) :=
  Finset.univ.filter (fun i : ZMod (q ^ m - 1) ↦
    0 < i.val ∧ qWeight q i.val < m * (q - 1) - ρ)

theorem puncturedGRMDefiningSet_def (q m ρ : ℕ) [NeZero (q ^ m - 1)] :
    puncturedGRMDefiningSet q m ρ =
      Finset.univ.filter (fun i : ZMod (q ^ m - 1) ↦
        0 < i.val ∧ qWeight q i.val < m * (q - 1) - ρ) := by
  rw [puncturedGRMDefiningSet]

@[simp, grind =]
theorem mem_puncturedGRMDefiningSet_iff {q m ρ : ℕ} [NeZero (q ^ m - 1)]
    {i : ZMod (q ^ m - 1)} :
    i ∈ puncturedGRMDefiningSet q m ρ ↔ 0 < i.val ∧ qWeight q i.val < m * (q - 1) - ρ := by
  simp [puncturedGRMDefiningSet_def]

/-- The full defining set $D(R_q(\rho, m)) = \{0 \le i < q^m - 1 \mid \mathrm{wt}_q(i) <
m(q - 1) - \rho\}$ of the Generalized Reed-Muller code $R_q(\rho, m)$. -/
def grmDefiningSet (q m ρ : ℕ) [NeZero (q ^ m - 1)] : Finset (ZMod (q ^ m - 1)) :=
  Finset.univ.filter (fun i : ZMod (q ^ m - 1) ↦ qWeight q i.val < m * (q - 1) - ρ)

theorem grmDefiningSet_def (q m ρ : ℕ) [NeZero (q ^ m - 1)] :
    grmDefiningSet q m ρ =
      Finset.univ.filter (fun i : ZMod (q ^ m - 1) ↦ qWeight q i.val < m * (q - 1) - ρ) := by
  rw [grmDefiningSet]

@[simp, grind =]
theorem mem_grmDefiningSet_iff {q m ρ : ℕ} [NeZero (q ^ m - 1)] {i : ZMod (q ^ m - 1)} :
    i ∈ grmDefiningSet q m ρ ↔ qWeight q i.val < m * (q - 1) - ρ := by
  simp [grmDefiningSet_def]

theorem puncturedGRMDefiningSet_eq_erase_zero (q m ρ : ℕ) [NeZero (q ^ m - 1)] :
    puncturedGRMDefiningSet q m ρ = (grmDefiningSet q m ρ).erase 0 := by
  ext i
  simp [ZMod.val_pos]

theorem isCyclotomicCosetClosed_puncturedGRMDefiningSet {q m : ℕ} [NeZero (q ^ m - 1)]
    (hq : 1 < q) (hm : 0 < m) (ρ : ℕ) :
    IsCyclotomicCosetClosed q (q ^ m - 1) (puncturedGRMDefiningSet q m ρ) := by
  rw [isCyclotomicCosetClosed_iff]
  intro a ha
  rw [mem_puncturedGRMDefiningSet_iff] at ha ⊢
  have hval : (a * (q : ZMod (q ^ m - 1))).val = (a.val * q) % (q ^ m - 1) := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod]
  have hwt : qWeight q (a * (q : ZMod (q ^ m - 1))).val = qWeight q a.val := by
    rw [hval, qWeight_mul_mod_pow_sub_one hq hm a.val_lt]
  rw [hwt]
  refine ⟨?_, ha.2⟩
  rw [← qWeight_pos_iff hq, hwt, qWeight_pos_iff hq]
  exact ha.1

theorem isCyclotomicCosetClosed_grmDefiningSet {q m : ℕ} [NeZero (q ^ m - 1)]
    (hq : 1 < q) (hm : 0 < m) (ρ : ℕ) :
    IsCyclotomicCosetClosed q (q ^ m - 1) (grmDefiningSet q m ρ) := by
  rw [isCyclotomicCosetClosed_iff]
  intro a ha
  rw [mem_grmDefiningSet_iff] at ha ⊢
  have hval : (a * (q : ZMod (q ^ m - 1))).val = (a.val * q) % (q ^ m - 1) := by
    rw [ZMod.val_mul, ZMod.val_natCast, Nat.mul_mod_mod]
  rwa [hval, qWeight_mul_mod_pow_sub_one hq hm a.val_lt]

/-- The punctured Generalized Reed-Muller code $R_q^*(\rho, m)$ of order $\rho$ and length
$q^m - 1$ over $F$ with respect to $\alpha \in E$. -/
def puncturedGRMCode (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (q m ρ : ℕ) [NeZero (q ^ m - 1)] (α : E) : TauCeti.LinearCode F (ZMod (q ^ m - 1)) :=
  cyclicCodeOfDefiningSet F α (puncturedGRMDefiningSet q m ρ)

theorem puncturedGRMCode_def (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (q m ρ : ℕ) [NeZero (q ^ m - 1)] (α : E) :
    puncturedGRMCode F q m ρ α = cyclicCodeOfDefiningSet F α (puncturedGRMDefiningSet q m ρ) := by
  rw [puncturedGRMCode]

/-- The Generalized Reed-Muller code $R_q(\rho, m)$ of order $\rho$ and length $q^m$ over $F$
with respect to $\alpha \in E$, defined directly from `grmDefiningSet q m ρ`. -/
def grmCode (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (q m ρ : ℕ) [NeZero (q ^ m - 1)] (α : E) :
    TauCeti.LinearCode F (Option (ZMod (q ^ m - 1))) :=
  extendedCodeOfDefiningSet F α (grmDefiningSet q m ρ)

theorem grmCode_def (F : Type*) [Field F] {E : Type*} [Field E] [Algebra F E]
    (q m ρ : ℕ) [NeZero (q ^ m - 1)] (α : E) :
    grmCode F q m ρ α = extendedCodeOfDefiningSet F α (grmDefiningSet q m ρ) := by
  rw [grmCode]

@[simp, grind =]
theorem mem_grmCode_iff [Field F] [Field E] [Algebra F E] {q m ρ : ℕ} [NeZero (q ^ m - 1)]
    {α : E} {c : Option (ZMod (q ^ m - 1)) → F} :
    c ∈ grmCode F q m ρ α ↔ ∀ s ∈ grmDefiningSet q m ρ, evalExtendedWord α s.val c = 0 := by
  rw [grmCode_def, mem_extendedCodeOfDefiningSet_iff]

/-- Whenever $\rho < m(q - 1)$, $0 \in D(R_q(\rho, m))$ and hence `grmCode` is the parity
extension of `puncturedGRMCode`. -/
theorem grmCode_eq_parityExtension_puncturedGRMCode [Field F] [Field E] [Algebra F E]
    {q m ρ : ℕ} [NeZero (q ^ m - 1)] (hρ : ρ < m * (q - 1)) (α : E) :
    grmCode F q m ρ α = TauCeti.parityExtension (puncturedGRMCode F q m ρ α) := by
  have h0 : (0 : ZMod (q ^ m - 1)) ∈ grmDefiningSet q m ρ := by
    rw [mem_grmDefiningSet_iff, ZMod.val_zero, qWeight_zero]; omega
  rw [grmCode_def, extendedCodeOfDefiningSet_eq_parityExtension α h0,
    ← puncturedGRMDefiningSet_eq_erase_zero, ← puncturedGRMCode_def]

/-- When $m(q - 1) \le \rho$, `grmDefiningSet q m ρ` is empty and `grmCode` is `⊤`. -/
theorem grmCode_eq_top_of_le [Field F] [Field E] [Algebra F E] {q m ρ : ℕ} [NeZero (q ^ m - 1)]
    (hρ : m * (q - 1) ≤ ρ) (α : E) :
    grmCode F q m ρ α = ⊤ := by
  rw [eq_top_iff]
  intro c _
  rw [mem_grmCode_iff]
  intro s hs
  rw [mem_grmDefiningSet_iff] at hs
  omega

/-- Every Generalized Reed-Muller code $R_q(\rho, m)$ with $\rho < m(q - 1)$ and
$\alpha^{q^m - 1} = 1$ is an extended cyclic code. -/
theorem isExtendedCyclicCode_grmCode [Field F] [Field E] [Algebra F E] {q m : ℕ}
    [NeZero (q ^ m - 1)] {ρ : ℕ} (hρ : ρ < m * (q - 1)) {α : E}
    (hα : α ^ (q ^ m - 1) = 1) :
    IsExtendedCyclicCode (grmCode F q m ρ α) := by
  rw [grmCode_eq_parityExtension_puncturedGRMCode hρ α, puncturedGRMCode_def]
  exact isExtendedCyclicCode_parityExtension_cyclicCodeOfDefiningSet hα
    (puncturedGRMDefiningSet q m ρ)

/-- At or above the upper boundary $m(q - 1) \le \rho$, `grmCode` equals `⊤` and is therefore
not an extended cyclic code. -/
theorem not_isExtendedCyclicCode_grmCode_of_le [Field F] [Field E] [Algebra F E] {q m ρ : ℕ}
    [NeZero (q ^ m - 1)] (hρ : m * (q - 1) ≤ ρ) (α : E) :
    ¬ IsExtendedCyclicCode (grmCode F q m ρ α) := by
  intro hC
  have hmem : (Pi.single (none : Option (ZMod (q ^ m - 1))) (1 : F)) ∈ grmCode F q m ρ α := by
    rw [grmCode_eq_top_of_le hρ α]
    trivial
  have hsum := (isExtendedCyclicCode_iff.mp hC).2 _ hmem
  have hsum1 : ∑ j : Option (ZMod (q ^ m - 1)),
      (Pi.single (none : Option (ZMod (q ^ m - 1))) (1 : F)) j = 1 := by
    rw [Fintype.sum_option]
    simp
  exact one_ne_zero (hsum1.symm.trans hsum)

end GRMDefs

/-! ### 2. Euclidean duality -/

section EuclideanDuality

variable {F E : Type*}

/-- For $1 < q$ and $0 < m$, $q$ and $q^m - 1$ are coprime. -/
theorem coprime_pow_sub_one {q m : ℕ} (hq : 1 < q) (hm : 0 < m) :
    Nat.Coprime q (q ^ m - 1) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  have hdvd_q : Nat.gcd q (q ^ m - 1) ∣ q := Nat.gcd_dvd_left q (q ^ m - 1)
  have hdvd_pow : Nat.gcd q (q ^ m - 1) ∣ q ^ m := dvd_trans hdvd_q (dvd_pow_self q hm.ne')
  have hdvd_sub : Nat.gcd q (q ^ m - 1) ∣ q ^ m - 1 := Nat.gcd_dvd_right q (q ^ m - 1)
  have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
  exact Nat.eq_one_of_dvd_one ((Nat.dvd_add_right hdvd_sub).mp (by rwa [Nat.sub_add_cancel h1]))

private lemma pow_val_add_eq_mul' [Monoid E] {n : ℕ} [NeZero n] {α : E} (hα : α ^ n = 1)
    (a b : ZMod n) : α ^ (a + b).val = α ^ a.val * α ^ b.val := by
  rw [← pow_add, ← Nat.div_add_mod (a.val + b.val) n, ← ZMod.val_add,
    pow_add, pow_mul, hα, one_pow, one_mul]

private lemma pow_val_pow_val_eq [CommMonoid E] {n : ℕ} {α : E} (hα : α ^ n = 1)
    (a b : ZMod n) : (α ^ a.val) ^ b.val = α ^ (a * b).val := by
  rw [← pow_mul, ← Nat.div_add_mod (a.val * b.val) n, ← ZMod.val_mul,
    pow_add, pow_mul, hα, one_pow, one_mul]

private lemma sum_pow_mul_val_eq_ite [Field E] {n : ℕ} [NeZero n] {α : E}
    (hα : IsPrimitiveRoot α n) (d : ZMod n) :
    (∑ t : ZMod n, α ^ (d * t).val) = if d = 0 then (n : E) else 0 := by
  split_ifs with hd
  · subst hd
    simp [ZMod.card]
  · have hshift :
        α ^ d.val * (∑ t : ZMod n, α ^ (d * t).val) = ∑ t : ZMod n, α ^ (d * t).val := by
      rw [Finset.mul_sum]
      refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod n))
        (fun t : ZMod n ↦ α ^ d.val * α ^ (d * t).val)
        (fun t : ZMod n ↦ α ^ (d * t).val) fun t ↦ ?_
      change α ^ d.val * α ^ (d * t).val = α ^ (d * (t + 1)).val
      rw [← pow_val_add_eq_mul' hα.pow_eq_one]
      congr 2
      ring
    have hne1 : α ^ d.val ≠ 1 :=
      hα.pow_ne_one_of_pos_of_lt (ZMod.val_pos.mpr hd).ne' d.val_lt
    have hmul0 : (α ^ d.val - 1) * (∑ t : ZMod n, α ^ (d * t).val) = 0 := by
      rw [sub_mul, one_mul, hshift, sub_self]
    exact (mul_eq_zero.mp hmul0).resolve_left (sub_ne_zero.mpr hne1)

private lemma natCast_pow_sub_one_eq_neg_one [Field F] [Fintype F] [Field E] [Algebra F E]
    {q m : ℕ} (hq : Fintype.card F = q) (hm : 0 < m) :
    ((q ^ m - 1 : ℕ) : E) = -1 := by
  have hq1 : 1 < q := hq ▸ Fintype.one_lt_card
  have h1 : 1 ≤ q ^ m := Nat.one_le_pow m q (by omega)
  have hqF : (q : F) = 0 := by rw [← hq, Nat.cast_card_eq_zero]
  have hpowF : ((q ^ m : ℕ) : F) = 0 := by rw [Nat.cast_pow, hqF, zero_pow hm.ne']
  have haddF : ((q ^ m - 1 : ℕ) : F) + 1 = 0 := by
    have : (((q ^ m - 1) + 1 : ℕ) : F) = 0 := by rw [Nat.sub_add_cancel h1, hpowF]
    simpa using this
  have hnegF : ((q ^ m - 1 : ℕ) : F) = -1 := eq_neg_of_add_eq_zero_left haddF
  simpa using congrArg (algebraMap F E) hnegF

private lemma algebraMap_dotProduct_parityExtend_add_sum_erase_eq_zero
    [Field F] [Fintype F] [Field E] [Algebra F E] {q m : ℕ} [NeZero (q ^ m - 1)]
    (hq : Fintype.card F = q) (hm : 0 < m) {α : E} (hα : IsPrimitiveRoot α (q ^ m - 1))
    (x y : ZMod (q ^ m - 1) → F) :
    algebraMap F E (TauCeti.parityExtend x ⬝ᵥ TauCeti.parityExtend y) +
      ∑ t ∈ Finset.univ.erase (0 : ZMod (q ^ m - 1)),
        evalCyclicWord (α ^ t.val) x * evalCyclicWord (α ^ (-t).val) y = 0 := by
  let n := q ^ m - 1
  have hnE : (n : E) = -1 := natCast_pow_sub_one_eq_neg_one (F := F) hq hm
  have hfull :
      (∑ t : ZMod n, evalCyclicWord (α ^ t.val) x * evalCyclicWord (α ^ (-t).val) y) =
        -∑ i : ZMod n, algebraMap F E (x i * y i) := by
    have hterm : ∀ t : ZMod n,
        evalCyclicWord (α ^ t.val) x * evalCyclicWord (α ^ (-t).val) y =
          ∑ i : ZMod n, ∑ k : ZMod n,
            algebraMap F E (x i * y k) * α ^ ((i - k) * t).val := fun t ↦ by
      rw [evalCyclicWord_def, evalCyclicWord_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [map_mul, mul_assoc (algebraMap F E (x i)),
        ← mul_assoc ((α ^ t.val) ^ i.val),
        mul_comm ((α ^ t.val) ^ i.val) (algebraMap F E (y k)),
        mul_assoc (algebraMap F E (y k)), ← mul_assoc,
        pow_val_pow_val_eq hα.pow_eq_one t i, pow_val_pow_val_eq hα.pow_eq_one (-t) k,
        ← pow_val_add_eq_mul' hα.pow_eq_one]
      have hring : t * i + -t * k = (i - k) * t := by ring
      rw [hring]
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hinner : ∀ i : ZMod n,
        (∑ t : ZMod n, ∑ k : ZMod n,
          algebraMap F E (x i * y k) * α ^ ((i - k) * t).val) =
          -algebraMap F E (x i * y i) := fun i ↦ by
      rw [Finset.sum_comm]
      have hsum_t : ∀ k : ZMod n,
          (∑ t : ZMod n, algebraMap F E (x i * y k) * α ^ ((i - k) * t).val) =
            if k = i then -algebraMap F E (x i * y i) else 0 := fun k ↦ by
        rw [← Finset.mul_sum, sum_pow_mul_val_eq_ite hα (i - k), hnE]
        by_cases hik : k = i
        · subst hik; simp
        · have hsub : i - k ≠ 0 := sub_ne_zero.mpr (Ne.symm hik)
          simp [hsub, hik]
      simp_rw [hsum_t]
      simp
    rw [Finset.sum_congr rfl fun i _ ↦ hinner i, Finset.sum_neg_distrib]
  have hzero :
      evalCyclicWord (α ^ (0 : ZMod n).val) x * evalCyclicWord (α ^ (-0 : ZMod n).val) y =
        algebraMap F E (TauCeti.parityExtend x none * TauCeti.parityExtend y none) := by
    simp only [neg_zero, ZMod.val_zero, pow_zero, evalCyclicWord_def, one_pow, mul_one,
      TauCeti.parityExtend_none, map_mul, map_sum, neg_mul_neg]
  have hsplit := Finset.add_sum_erase Finset.univ
    (fun t : ZMod n ↦ evalCyclicWord (α ^ t.val) x * evalCyclicWord (α ^ (-t).val) y)
    (Finset.mem_univ (0 : ZMod n))
  rw [hzero, hfull] at hsplit
  have hdot :
      algebraMap F E (TauCeti.parityExtend x ⬝ᵥ TauCeti.parityExtend y) =
        (∑ i : ZMod n, algebraMap F E (x i * y i)) +
          algebraMap F E (TauCeti.parityExtend x none * TauCeti.parityExtend y none) := by
    simp [dotProduct, Fintype.sum_option, add_comm]
    rfl
  rw [hdot, add_assoc, hsplit, add_neg_cancel]

private lemma val_neg_of_ne_zero {n : ℕ} [NeZero n] {t : ZMod n} (ht : t ≠ 0) :
    (-t).val = n - t.val := by
  have ht_lt : t.val < n := t.val_lt
  have hcast : ((n - t.val : ℕ) : ZMod n) = -t := by
    rw [Nat.cast_sub (le_of_lt ht_lt), ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
  rw [← hcast, ZMod.val_natCast_of_lt (by have := ZMod.val_pos.mpr ht; omega)]

/-- Complementarity of the punctured GRM defining sets of orders $\rho$ and
$m(q - 1) - \rho - 1$: for $t \ne 0 \in \mathbb{Z}_{q^m - 1}$,
$t \in D(R_q^*(m(q - 1) - \rho - 1, m)) \iff -t \notin D(R_q^*(\rho, m))$. -/
theorem mem_puncturedGRMDefiningSet_dual_iff_neg_notMem {q m ρ : ℕ} [NeZero (q ^ m - 1)]
    (hq : 1 < q) (hρ : ρ < m * (q - 1)) {t : ZMod (q ^ m - 1)} (ht : t ≠ 0) :
    t ∈ puncturedGRMDefiningSet q m (m * (q - 1) - ρ - 1) ↔
      -t ∉ puncturedGRMDefiningSet q m ρ := by
  have hneg_ne : -t ≠ 0 := neg_ne_zero.mpr ht
  have ht_pos : 0 < t.val := ZMod.val_pos.mpr ht
  have hneg_pos : 0 < (-t).val := ZMod.val_pos.mpr hneg_ne
  have hwt_le : qWeight q t.val ≤ m * (q - 1) :=
    qWeight_le_mul_sub_one hq (le_of_lt t.val_lt)
  have hwt_neg : qWeight q (-t).val = m * (q - 1) - qWeight q t.val := by
    rw [val_neg_of_ne_zero ht, qWeight_sub_of_le hq (le_of_lt t.val_lt)]
  simp only [mem_puncturedGRMDefiningSet_iff, ht_pos, hneg_pos, true_and, hwt_neg]
  omega

/-- The cardinalities of the punctured GRM defining sets of orders $\rho$ and
$m(q - 1) - \rho - 1$ sum to $q^m - 2$. -/
theorem card_puncturedGRMDefiningSet_add_card_dual {q m ρ : ℕ} [NeZero (q ^ m - 1)]
    (hq : 1 < q) (hρ : ρ < m * (q - 1)) :
    (puncturedGRMDefiningSet q m ρ).card +
      (puncturedGRMDefiningSet q m (m * (q - 1) - ρ - 1)).card = q ^ m - 1 - 1 := by
  let S : Finset (ZMod (q ^ m - 1)) := Finset.univ.erase 0
  have hD₂_sub : puncturedGRMDefiningSet q m (m * (q - 1) - ρ - 1) ⊆ S := fun t ht ↦
    Finset.mem_erase.mpr ⟨ZMod.val_pos.mp (mem_puncturedGRMDefiningSet_iff.mp ht).1,
      Finset.mem_univ t⟩
  have hbij :
      (S \ puncturedGRMDefiningSet q m (m * (q - 1) - ρ - 1)).card =
        (puncturedGRMDefiningSet q m ρ).card := by
    refine Finset.card_bij (fun t _ ↦ -t) (fun t ht ↦ ?_) (fun t₁ _ t₂ _ h ↦ neg_inj.mp h)
      (fun s hs ↦ ?_)
    · obtain ⟨htS, htD₂⟩ := Finset.mem_sdiff.mp ht
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp htS).1
      exact not_not.mp ((mem_puncturedGRMDefiningSet_dual_iff_neg_notMem hq hρ ht0).not.mp htD₂)
    · have hs0 : s ≠ 0 := ZMod.val_pos.mp (mem_puncturedGRMDefiningSet_iff.mp hs).1
      have hneg0 : -s ≠ 0 := neg_ne_zero.mpr hs0
      refine ⟨-s, Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hneg0, Finset.mem_univ _⟩, ?_⟩,
        neg_neg s⟩
      rw [mem_puncturedGRMDefiningSet_dual_iff_neg_notMem hq hρ hneg0, neg_neg, not_not]
      exact hs
  have hsum :
      (S \ puncturedGRMDefiningSet q m (m * (q - 1) - ρ - 1)).card +
        (puncturedGRMDefiningSet q m (m * (q - 1) - ρ - 1)).card = S.card :=
    Finset.card_sdiff_add_card_eq_card hD₂_sub
  have hS_card : S.card = q ^ m - 1 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ (0 : ZMod (q ^ m - 1))),
      Finset.card_univ, ZMod.card]
  omega

/-- Euclidean duality of Generalized Reed-Muller codes: over a finite field $F$ of cardinality
$q$, for $0 < m$, $\rho < m(q - 1)$, and a primitive $(q^m - 1)$-th root of unity $\alpha \in E$,
$R_q(\rho, m)^\perp = R_q(m(q - 1) - \rho - 1, m)$. -/
theorem euclideanDual_grmCode [Field F] [Fintype F] [Field E] [Algebra F E] {q m : ℕ}
    [NeZero (q ^ m - 1)] (hq : Fintype.card F = q) (hm : 0 < m) {α : E}
    (hα : IsPrimitiveRoot α (q ^ m - 1)) {ρ : ℕ} (hρ : ρ < m * (q - 1)) :
    (grmCode F q m ρ α).euclideanDual = grmCode F q m (m * (q - 1) - ρ - 1) α := by
  subst hq
  have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hle :
      grmCode F (Fintype.card F) m (m * (Fintype.card F - 1) - ρ - 1) α ≤
        (grmCode F (Fintype.card F) m ρ α).euclideanDual := by
    intro cy hcy
    rw [grmCode_eq_parityExtension_puncturedGRMCode (by omega) α, TauCeti.parityExtension_def,
      Submodule.mem_map] at hcy
    obtain ⟨y, hy, rfl⟩ := hcy
    rw [Submodule.mem_euclideanDual]
    intro cx hcx
    rw [grmCode_eq_parityExtension_puncturedGRMCode hρ α, TauCeti.parityExtension_def,
      Submodule.mem_map] at hcx
    obtain ⟨x, hx, rfl⟩ := hcx
    apply (algebraMap F E).injective
    rw [map_zero]
    have hparseval :=
      algebraMap_dotProduct_parityExtend_add_sum_erase_eq_zero rfl hm hα x y
    have hsum0 :
        (∑ t ∈ Finset.univ.erase (0 : ZMod (Fintype.card F ^ m - 1)),
          evalCyclicWord (α ^ t.val) x * evalCyclicWord (α ^ (-t).val) y) = 0 := by
      refine Finset.sum_eq_zero fun t ht ↦ ?_
      have ht0 : t ≠ 0 := (Finset.mem_erase.mp ht).1
      rw [puncturedGRMCode_def, mem_cyclicCodeOfDefiningSet_iff] at hx hy
      by_cases ht1 : t ∈ puncturedGRMDefiningSet (Fintype.card F) m ρ
      · rw [hx t ht1, zero_mul]
      · have hneg2 :
            -t ∈ puncturedGRMDefiningSet (Fintype.card F) m (m * (Fintype.card F - 1) - ρ - 1) := by
          have hneg0 : -t ≠ 0 := neg_ne_zero.mpr ht0
          rw [mem_puncturedGRMDefiningSet_dual_iff_neg_notMem hq1 hρ hneg0, neg_neg]
          exact ht1
        rw [hy (-t) hneg2, mul_zero]
    rw [hsum0, add_zero] at hparseval
    exact hparseval
  have hcop : Nat.Coprime (Fintype.card F) (Fintype.card F ^ m - 1) := coprime_pow_sub_one hq1 hm
  have hdim1 :
      Module.finrank F (grmCode F (Fintype.card F) m ρ α) =
        (Fintype.card F ^ m - 1) - (puncturedGRMDefiningSet (Fintype.card F) m ρ).card := by
    rw [grmCode_eq_parityExtension_puncturedGRMCode hρ α, TauCeti.finrank_parityExtension,
      puncturedGRMCode_def, finrank_cyclicCodeOfDefiningSet hcop hα _
        (isCyclotomicCosetClosed_puncturedGRMDefiningSet hq1 hm ρ)]
  have hdim2 :
      Module.finrank F (grmCode F (Fintype.card F) m (m * (Fintype.card F - 1) - ρ - 1) α) =
        (Fintype.card F ^ m - 1) -
          (puncturedGRMDefiningSet (Fintype.card F) m (m * (Fintype.card F - 1) - ρ - 1)).card := by
    rw [grmCode_eq_parityExtension_puncturedGRMCode (by omega) α, TauCeti.finrank_parityExtension,
      puncturedGRMCode_def, finrank_cyclicCodeOfDefiningSet hcop hα _
        (isCyclotomicCosetClosed_puncturedGRMDefiningSet hq1 hm _)]
  have hdual_dim := Submodule.finrank_add_finrank_euclideanDual (grmCode F (Fintype.card F) m ρ α)
  rw [Fintype.card_option, ZMod.card] at hdual_dim
  have hcards := card_puncturedGRMDefiningSet_add_card_dual hq1 hρ
  have hpos_n : 0 < Fintype.card F ^ m - 1 := NeZero.pos (Fintype.card F ^ m - 1)
  have hdim_eq :
      Module.finrank F (grmCode F (Fintype.card F) m (m * (Fintype.card F - 1) - ρ - 1) α) =
        Module.finrank F (grmCode F (Fintype.card F) m ρ α).euclideanDual := by
    omega
  exact (Submodule.eq_of_le_of_finrank_eq hle hdim_eq).symm

/-- Euclidean dual of first-order GRM codes: $R_q(1, m)^\perp = R_q(m(q - 1) - 2, m)$. -/
theorem euclideanDual_grmCode_one [Field F] [Fintype F] [Field E] [Algebra F E] {q m : ℕ}
    [NeZero (q ^ m - 1)] (hq : Fintype.card F = q) (hm : 0 < m)
    (h1 : 1 < m * (q - 1)) {α : E} (hα : IsPrimitiveRoot α (q ^ m - 1)) :
    (grmCode F q m 1 α).euclideanDual = grmCode F q m (m * (q - 1) - 2) α :=
  euclideanDual_grmCode hq hm hα h1

/-- Euclidean dual of second-order GRM codes: $R_q(2, m)^\perp = R_q(m(q - 1) - 3, m)$. -/
theorem euclideanDual_grmCode_two [Field F] [Fintype F] [Field E] [Algebra F E] {q m : ℕ}
    [NeZero (q ^ m - 1)] (hq : Fintype.card F = q) (hm : 0 < m)
    (h2 : 2 < m * (q - 1)) {α : E} (hα : IsPrimitiveRoot α (q ^ m - 1)) :
    (grmCode F q m 2 α).euclideanDual = grmCode F q m (m * (q - 1) - 3) α :=
  euclideanDual_grmCode hq hm hα h2

end EuclideanDuality

end Papers.arxiv_2401_16911
