module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nurdagül Anbar, Sadmir Kudin, Wilfried Meidl,
Enes Pasalic, and Alexandr Polujan, "Vectorial Negabent Concepts: Similarities, Differences, and
Generalizations", arXiv:2402.05677 (v1), https://arxiv.org/abs/2402.05677. Original paper copyright
(c) 2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2402_05677.GeneralizedBent

import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace

/-!
# Dyadic Scaling Criterion, Odd-Dimension Non-Existence, and Bent Partitions

This module formalizes the dyadic scaling characterization of `ℤ_{2^k}`-bent functions,
non-existence of `ℤ_{2^k}`-bent functions in odd dimension, bent partitions, normal bent
partitions, Proposition 3.3 (`\cite[Theorem 6]{nuwi22}`), and Desarguesian spread constructions
from Section 3 (lines 463–498) of Anbar, Kudin, Meidl, Pasalic, and Polujan
(`arXiv:2402.05677v1`).

## Main declarations

* `isMvZ2kBent_iff_forall_two_pow_mul_isMvGbent`,
  `isUnivariateZ2kBent_iff_forall_two_pow_mul_isUnivariateGbent`,
  `isBivariateZ2kBent_iff_forall_two_pow_mul_isBivariateGbent`: dyadic scaling criteria equating
  `ℤ_{2^k}`-bentness of `f` with `gbent`ness of `2 ^ t * f` for all `t < k`.
* `IsMvZ2kBent.bit_zero_isBent`, `IsUnivariateZ2kBent.bit_zero_isBent`,
  `not_isMvZ2kBent_of_odd`, `not_isUnivariateZ2kBent_of_odd`: bentness of the least-significant
  Boolean bit `a₀` and odd-dimension non-existence of `ℤ_{2^k}`-bent functions.
* `IsBentPartition`, `IsNormalBentPartition`, `IsNormalBentPartition.isBentPartition_union`:
  bent partitions and normal bent partitions (Definition 3.2).
* `IsNormalBentPartition.isMvZ2kBent`: construction of `ℤ_{2^k}`-bent functions from normal
  bent partitions (`\cite[Theorem 6]{nuwi22}`).
* `exists_isNormalBentPartition_two_mul`, `exists_isMvZ2kBent_two_mul`,
  `exists_isMvZ2kBent_four_two`: Desarguesian spread normal bent partitions on `𝔽₂^{2m}` for
  `1 ≤ k ≤ m` and resulting `ℤ_{2^k}`-bent non-vacuity witnesses.

## Source correspondence

* Section 3 (lines 463–468): `isMvZ2kBent_iff_forall_two_pow_mul_isMvGbent`,
  `isUnivariateZ2kBent_iff_forall_two_pow_mul_isUnivariateGbent`,
  `isBivariateZ2kBent_iff_forall_two_pow_mul_isBivariateGbent`, `IsMvZ2kBent.bit_zero_isBent`,
  `IsUnivariateZ2kBent.bit_zero_isBent`, `not_isMvZ2kBent_of_odd`,
  `not_isUnivariateZ2kBent_of_odd`.
* Section 3, Definition 3.2 (`\label{bepadef}`, lines 473–492): `IsBentPartition`,
  `IsNormalBentPartition`, `IsNormalBentPartition.isBentPartition_union`.
* Section 3, Proposition (`\cite[Theorem 6]{nuwi22}`, lines 496–498):
  `IsNormalBentPartition.isMvZ2kBent`, `exists_isNormalBentPartition_two_mul`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2402_05677

open Finset

/-! ### 1. Dyadic Scaling Criterion and Odd-Dimension Non-Existence -/

private lemma zmod2_cases_bp : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide

private lemma neg_one_pow_zmod2_add_bp (a b : ZMod 2) :
    (-1 : ℂ) ^ (a + b).val = (-1 : ℂ) ^ a.val * (-1 : ℂ) ^ b.val := by
  rcases zmod2_cases_bp a with rfl | rfl <;> rcases zmod2_cases_bp b with rfl | rfl <;>
    simp [CharTwo.add_self_eq_zero, ZMod.val_zero, ZMod.val_one]

private lemma neg_one_pow_mod_two (m : ℕ) : (-1 : ℂ) ^ m = (-1 : ℂ) ^ (m % 2) := by
  conv_lhs => rw [← Nat.div_add_mod m 2, pow_add, pow_mul]
  norm_num

private lemma two_rpow_half_sq_bp (d : ℕ) : ((2 : ℝ) ^ ((d : ℝ) / 2)) ^ 2 = (2 : ℝ) ^ d := by
  rw [← Real.rpow_natCast ((2 : ℝ) ^ ((d : ℝ) / 2)) 2,
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
    show (d : ℝ) / 2 * ((2 : ℕ) : ℝ) = (d : ℝ) by push_cast; ring, Real.rpow_natCast]

private lemma norm_eq_two_rpow_half_iff_natCast (z : ℂ) (d : ℕ) :
    ‖z‖ = (2 : ℝ) ^ ((d : ℝ) / 2) ↔ ‖z‖ ^ 2 = ((2 ^ d : ℕ) : ℝ) := by
  have hpos : 0 ≤ (2 : ℝ) ^ ((d : ℝ) / 2) := by positivity
  rw [show ((2 ^ d : ℕ) : ℝ) = (2 : ℝ) ^ d by push_cast; rfl]
  exact ⟨fun h ↦ by rw [h, two_rpow_half_sq_bp],
    fun h ↦ by nlinarith [norm_nonneg z, two_rpow_half_sq_bp d]⟩

private lemma norm_eq_two_pow_iff_natCast (z : ℂ) (m : ℕ) :
    ‖z‖ = (2 : ℝ) ^ m ↔ ‖z‖ ^ 2 = ((2 ^ (2 * m) : ℕ) : ℝ) := by
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ m := by positivity
  rw [show ((2 ^ (2 * m) : ℕ) : ℝ) = ((2 : ℝ) ^ m) ^ 2 by push_cast; rw [mul_comm, pow_mul]]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by nlinarith [norm_nonneg z]⟩

private lemma exists_two_pow_mul_odd : ∀ n : ℕ, 0 < n → ∃ t m : ℕ, n = 2 ^ t * m ∧ Odd m := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hev : 2 ∣ n
    · rcases hev with ⟨q, rfl⟩
      obtain ⟨t, m, hqm, hm⟩ := ih q (by omega) (by omega)
      exact ⟨t + 1, m, by rw [hqm, pow_succ']; ring, hm⟩
    · exact ⟨0, n, by simp, Nat.not_even_iff_odd.mp fun ⟨q, hq⟩ ↦ hev ⟨q, by omega⟩⟩

private lemma forall_nz_norm_sq_genSum_iff_forall_two_pow
    {α : Type*} [Fintype α] {k : ℕ} (B : α → α → ZMod 2)
    (f : α → ZMod (2 ^ k)) (N : ℕ) :
    (∀ c : ZMod (2 ^ k), c ≠ 0 → ∀ u : α,
        ‖∑ x : α, (zetaTwoPow k) ^ (c.val * (f x).val) * (-1 : ℂ) ^ (B u x).val‖ ^ 2 =
          (N : ℝ)) ↔
      ∀ t : ℕ, t < k → ∀ u : α,
        ‖∑ x : α, (zetaTwoPow k) ^ ((1 : ZMod (2 ^ k)).val *
            (((2 ^ t : ZMod (2 ^ k)) * f x).val)) * (-1 : ℂ) ^ (B u x).val‖ ^ 2 =
          (N : ℝ) := by
  have hsum_eq : ∀ (c : ZMod (2 ^ k)) (g : α → ZMod (2 ^ k)) (u : α),
      (∑ x : α, (zetaTwoPow k) ^ (c.val * (g x).val) * (-1 : ℂ) ^ (B u x).val) =
        ∑ x : α, (-1 : ℂ) ^ (B u x).val * ZMod.stdAddChar (c * g x) := fun c g u ↦
    Finset.sum_congr rfl fun x _ ↦ by
      rw [zetaTwoPow_pow_val_mul_val_eq_stdAddChar, mul_comm]
  simp_rw [hsum_eq, one_mul]
  constructor
  · intro h t ht u
    have hlt : 2 ^ t < 2 ^ k := Nat.pow_lt_pow_right (by norm_num) ht
    have hc_val : (2 ^ t : ZMod (2 ^ k)).val = 2 ^ t := by
      simpa using ZMod.val_natCast_of_lt (n := 2 ^ k) hlt
    have hc0 : (2 ^ t : ZMod (2 ^ k)) ≠ 0 := fun h0 ↦ by
      rw [h0, ZMod.val_zero] at hc_val
      have htpos : 0 < 2 ^ t := by positivity
      omega
    exact h (2 ^ t : ZMod (2 ^ k)) hc0 u
  · intro h c hc u
    have hc_pos : 0 < c.val := Nat.pos_of_ne_zero fun hz ↦
      hc (ZMod.val_injective _ (hz.trans ZMod.val_zero.symm))
    obtain ⟨t, m, hcm, hm_odd⟩ := exists_two_pow_mul_odd c.val hc_pos
    have hm_pos : 0 < m := by rcases hm_odd with ⟨r, rfl⟩; omega
    have hpow_le : 2 ^ t ≤ c.val := hcm ▸ Nat.le_mul_of_pos_right _ hm_pos
    have ht : t < k := by
      by_contra hkt
      have hle := Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (not_lt.mp hkt)
      have hlt := c.val_lt; omega
    let d : ZMod (2 ^ k) := (m : ZMod (2 ^ k))
    have hm2 : m.Coprime 2 := Nat.Coprime.symm (Nat.prime_two.coprime_iff_not_dvd.mpr
      fun ⟨s, hs⟩ ↦ by rcases hm_odd with ⟨r, rfl⟩; omega)
    have hd_unit : IsUnit d := (ZMod.isUnit_iff_coprime m (2 ^ k)).mpr (hm2.pow_right k)
    have hc_eq : c = d * (2 ^ t : ZMod (2 ^ k)) := by
      calc c = (c.val : ZMod (2 ^ k)) := (ZMod.natCast_zmod_val c).symm
        _ = ((2 ^ t * m : ℕ) : ZMod (2 ^ k)) := by rw [hcm]
        _ = d * (2 ^ t : ZMod (2 ^ k)) := by push_cast; ring
    have hrewrite :
        (∑ x : α, (-1 : ℂ) ^ (B u x).val * ZMod.stdAddChar (c * f x)) =
          ∑ x : α, (-1 : ℂ) ^ (B u x).val *
            ZMod.stdAddChar (d * ((2 ^ t : ZMod (2 ^ k)) * f x)) :=
      Finset.sum_congr rfl fun x _ ↦ by rw [hc_eq, mul_assoc]
    rw [hrewrite, norm_sq_sum_neg_one_pow_mul_stdAddChar_mul_unit_iff _ _ hd_unit]
    exact h t ht u

/-- **Dyadic scaling criterion (multivariate, lines 463–464)**: a generalized Boolean function
`f : (Fin n → ZMod 2) → ZMod (2 ^ k)` is `ℤ_{2^k}`-bent if and only if `2 ^ t * f` is gbent for
every `t < k`. -/
theorem isMvZ2kBent_iff_forall_two_pow_mul_isMvGbent {n k : ℕ}
    (f : (Fin n → ZMod 2) → ZMod (2 ^ k)) :
    IsMvZ2kBent f ↔ ∀ t : ℕ, t < k → IsMvGbent (fun x ↦ (2 ^ t : ZMod (2 ^ k)) * f x) := by
  rw [isMvZ2kBent_iff]
  simp_rw [isMvGbent_iff, mvGenHadamard_apply, norm_eq_two_rpow_half_iff_natCast]
  exact forall_nz_norm_sq_genSum_iff_forall_two_pow (fun u x ↦ u ⬝ᵥ x) f (2 ^ n)

/-- **Dyadic scaling criterion (univariate, lines 463–464)**: `f : E → ZMod (2 ^ k)` is
univariate `ℤ_{2^k}`-bent if and only if `2 ^ t * f` is univariate gbent for every `t < k`. -/
theorem isUnivariateZ2kBent_iff_forall_two_pow_mul_isUnivariateGbent
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ} (f : E → ZMod (2 ^ k)) :
    IsUnivariateZ2kBent f ↔
      ∀ t : ℕ, t < k → IsUnivariateGbent (fun x ↦ (2 ^ t : ZMod (2 ^ k)) * f x) := by
  let _ := Fintype.ofFinite E
  rw [isUnivariateZ2kBent_iff]
  simp_rw [isUnivariateGbent_iff, univariateGenHadamard_eq_sum, norm_eq_two_rpow_half_iff_natCast]
  exact forall_nz_norm_sq_genSum_iff_forall_two_pow
    (fun u x ↦ Algebra.trace (ZMod 2) E (u * x)) f (2 ^ Module.finrank (ZMod 2) E)

/-- **Dyadic scaling criterion (bivariate, lines 463–464)**: `f : E × E → ZMod (2 ^ k)` is
bivariate `ℤ_{2^k}`-bent if and only if `2 ^ t * f` is bivariate gbent for every `t < k`. -/
theorem isBivariateZ2kBent_iff_forall_two_pow_mul_isBivariateGbent
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ} (f : E × E → ZMod (2 ^ k)) :
    IsBivariateZ2kBent f ↔
      ∀ t : ℕ, t < k → IsBivariateGbent (fun x ↦ (2 ^ t : ZMod (2 ^ k)) * f x) := by
  let _ := Fintype.ofFinite E
  rw [isBivariateZ2kBent_iff]
  simp_rw [isBivariateGbent_iff, bivariateGenHadamard_eq_sum, norm_eq_two_pow_iff_natCast]
  exact forall_nz_norm_sq_genSum_iff_forall_two_pow
    (fun u x ↦ Algebra.trace (ZMod 2) E (u.1 * x.1 + u.2 * x.2)) f
    (2 ^ (2 * Module.finrank (ZMod 2) E))

private lemma stdAddChar_twoPow_sub_one_mul {k : ℕ} (hk : 1 ≤ k) (z : ZMod (2 ^ k)) :
    ZMod.stdAddChar ((2 ^ (k - 1) : ZMod (2 ^ k)) * z) =
      (-1 : ℂ) ^ (zmodTwoPowBit z ⟨0, hk⟩).val := by
  have hcast : (2 ^ (k - 1) : ZMod (2 ^ k)) * z =
      ((2 ^ (k - 1) * z.val : ℕ) : ZMod (2 ^ k)) := by
    push_cast; simp only [ZMod.natCast_zmod_val]
  rw [hcast, ← zetaTwoPow_pow_eq_stdAddChar_natCast, pow_mul, zetaTwoPow_pow_half hk,
    val_zmodTwoPowBit, pow_zero, Nat.div_one, neg_one_pow_mod_two]

/-- For `1 ≤ k`, the least-significant Boolean bit `a₀(x) = zmodTwoPowBit (f x) ⟨0, hk⟩` of a
multivariate `ℤ_{2^k}`-bent function `f` is Boolean bent (lines 465–467). -/
theorem IsMvZ2kBent.bit_zero_isBent {n k : ℕ} {f : (Fin n → ZMod 2) → ZMod (2 ^ k)}
    (hk : 1 ≤ k) (hf : IsMvZ2kBent f) :
    IsMultivariateBent (fun x ↦ zmodTwoPowBit (f x) ⟨0, hk⟩) := by
  have hgb := isMvGbent_iff.mp
    ((isMvZ2kBent_iff_forall_two_pow_mul_isMvGbent f).mp hf (k - 1) (by omega))
  refine isMultivariateBent_iff.mpr fun u ↦ (congrArg norm ?_).trans (hgb u)
  rw [multivariateWalsh_def, mvGenHadamard_apply]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [zetaTwoPow_pow_val_mul_val_eq_stdAddChar, one_mul,
    stdAddChar_twoPow_sub_one_mul hk (f x), neg_one_pow_zmod2_add_bp]

/-- For `1 ≤ k`, the least-significant Boolean bit `a₀(x) = zmodTwoPowBit (f x) ⟨0, hk⟩` of a
univariate `ℤ_{2^k}`-bent function `f : E → ZMod (2 ^ k)` is univariate Boolean bent
(lines 465–467). -/
theorem IsUnivariateZ2kBent.bit_zero_isBent
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ} {f : E → ZMod (2 ^ k)}
    (hk : 1 ≤ k) (hf : IsUnivariateZ2kBent f) :
    IsUnivariateBent (fun x ↦ zmodTwoPowBit (f x) ⟨0, hk⟩) := by
  let _ := Fintype.ofFinite E
  have hgb := isUnivariateGbent_iff.mp
    ((isUnivariateZ2kBent_iff_forall_two_pow_mul_isUnivariateGbent f).mp hf (k - 1) (by omega))
  refine isUnivariateBent_iff.mpr fun u ↦ (congrArg norm ?_).trans (hgb u)
  rw [univariateWalsh_eq_sum, univariateGenHadamard_eq_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [zetaTwoPow_pow_val_mul_val_eq_stdAddChar, one_mul,
    stdAddChar_twoPow_sub_one_mul hk (f x), neg_one_pow_zmod2_add_bp]

/-- **Odd-dimension non-existence (multivariate, lines 467–468)**: for `1 ≤ k` and odd `n`, there
exist no `ℤ_{2^k}`-bent functions `(Fin n → ZMod 2) → ZMod (2 ^ k)`. -/
theorem not_isMvZ2kBent_of_odd {n k : ℕ} (hk : 1 ≤ k) (hn : Odd n)
    (f : (Fin n → ZMod 2) → ZMod (2 ^ k)) : ¬ IsMvZ2kBent f :=
  fun hf ↦ (Nat.not_even_iff_odd.mpr hn) (hf.bit_zero_isBent hk).even

/-- **Odd-dimension non-existence (univariate, lines 467–468)**: for `1 ≤ k` and odd
`[E : 𝔽₂]`, there exist no `ℤ_{2^k}`-bent functions `E → ZMod (2 ^ k)`. -/
theorem not_isUnivariateZ2kBent_of_odd
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {k : ℕ} (hk : 1 ≤ k)
    (hn : Odd (Module.finrank (ZMod 2) E)) (f : E → ZMod (2 ^ k)) :
    ¬ IsUnivariateZ2kBent f :=
  fun hf ↦ (Nat.not_even_iff_odd.mpr hn) (hf.bit_zero_isBent hk).even

/-! ### 2. Bent Partitions and Normal Bent Partitions -/

/-- A *bent partition* of `𝔽₂ⁿ` of even depth `|ι|` (Definition 3.2(i)): a
partition `{A_i | i ∈ ι}` of `Fin n → ZMod 2` into nonempty subsets such that every Boolean
function whose support is the union of `|ι| / 2` blocks `A_i` is bent. -/
def IsBentPartition {n : ℕ} {ι : Type*} [Fintype ι] (A : ι → Set (Fin n → ZMod 2)) : Prop :=
  Even (Fintype.card ι) ∧ Set.PairwiseDisjoint Set.univ A ∧ (⋃ i, A i) = Set.univ ∧
    (∀ i, (A i).Nonempty) ∧
    ∀ f : (Fin n → ZMod 2) → ZMod 2,
      (∃ S : Finset ι, #S * 2 = Fintype.card ι ∧ {x | f x = 1} = ⋃ i ∈ S, A i) →
        IsMultivariateBent f

theorem isBentPartition_def {n : ℕ} {ι : Type*} [Fintype ι] (A : ι → Set (Fin n → ZMod 2)) :
    IsBentPartition A =
      (Even (Fintype.card ι) ∧ Set.PairwiseDisjoint Set.univ A ∧ (⋃ i, A i) = Set.univ ∧
        (∀ i, (A i).Nonempty) ∧
        ∀ f : (Fin n → ZMod 2) → ZMod 2,
          (∃ S : Finset ι, #S * 2 = Fintype.card ι ∧ {x | f x = 1} = ⋃ i ∈ S, A i) →
            IsMultivariateBent f) := by rfl

@[simp, grind =]
theorem isBentPartition_iff {n : ℕ} {ι : Type*} [Fintype ι] {A : ι → Set (Fin n → ZMod 2)} :
    IsBentPartition A ↔
      Even (Fintype.card ι) ∧ Set.PairwiseDisjoint Set.univ A ∧ (⋃ i, A i) = Set.univ ∧
        (∀ i, (A i).Nonempty) ∧
        ∀ f : (Fin n → ZMod 2) → ZMod 2,
          (∃ S : Finset ι, #S * 2 = Fintype.card ι ∧ {x | f x = 1} = ⋃ i ∈ S, A i) →
            IsMultivariateBent f := Iff.rfl

/-- A *normal bent partition* of `𝔽₂ⁿ` of even depth `|ι|`
(Definition 3.2(ii)): a partition `{U, A_i | i ∈ ι}` of `Fin n → ZMod 2`
into nonempty subsets such that every Boolean function constant on `U`, equal to `1` on `|ι| / 2`
blocks `A_i`, and equal to `0` on the remaining blocks is bent. -/
def IsNormalBentPartition {n : ℕ} {ι : Type*} [Fintype ι]
    (U : Set (Fin n → ZMod 2)) (A : ι → Set (Fin n → ZMod 2)) : Prop :=
  Even (Fintype.card ι) ∧ Set.PairwiseDisjoint Set.univ A ∧ (∀ i, Disjoint U (A i)) ∧
    U ∪ (⋃ i, A i) = Set.univ ∧ U.Nonempty ∧ (∀ i, (A i).Nonempty) ∧
    ∀ f : (Fin n → ZMod 2) → ZMod 2,
      (∃ (u₀ : ZMod 2) (S : Finset ι), #S * 2 = Fintype.card ι ∧
        (∀ x ∈ U, f x = u₀) ∧ (∀ i ∈ S, ∀ x ∈ A i, f x = 1) ∧
        (∀ i ∉ S, ∀ x ∈ A i, f x = 0)) →
        IsMultivariateBent f

theorem isNormalBentPartition_def {n : ℕ} {ι : Type*} [Fintype ι]
    (U : Set (Fin n → ZMod 2)) (A : ι → Set (Fin n → ZMod 2)) :
    IsNormalBentPartition U A =
      (Even (Fintype.card ι) ∧ Set.PairwiseDisjoint Set.univ A ∧ (∀ i, Disjoint U (A i)) ∧
        U ∪ (⋃ i, A i) = Set.univ ∧ U.Nonempty ∧ (∀ i, (A i).Nonempty) ∧
        ∀ f : (Fin n → ZMod 2) → ZMod 2,
          (∃ (u₀ : ZMod 2) (S : Finset ι), #S * 2 = Fintype.card ι ∧
            (∀ x ∈ U, f x = u₀) ∧ (∀ i ∈ S, ∀ x ∈ A i, f x = 1) ∧
            (∀ i ∉ S, ∀ x ∈ A i, f x = 0)) →
            IsMultivariateBent f) := by rfl

@[simp, grind =]
theorem isNormalBentPartition_iff {n : ℕ} {ι : Type*} [Fintype ι]
    {U : Set (Fin n → ZMod 2)} {A : ι → Set (Fin n → ZMod 2)} :
    IsNormalBentPartition U A ↔
      Even (Fintype.card ι) ∧ Set.PairwiseDisjoint Set.univ A ∧ (∀ i, Disjoint U (A i)) ∧
        U ∪ (⋃ i, A i) = Set.univ ∧ U.Nonempty ∧ (∀ i, (A i).Nonempty) ∧
        ∀ f : (Fin n → ZMod 2) → ZMod 2,
          (∃ (u₀ : ZMod 2) (S : Finset ι), #S * 2 = Fintype.card ι ∧
            (∀ x ∈ U, f x = u₀) ∧ (∀ i ∈ S, ∀ x ∈ A i, f x = 1) ∧
            (∀ i ∉ S, ∀ x ∈ A i, f x = 0)) →
            IsMultivariateBent f := Iff.rfl

/-- Merging `U` with any block `A i₀` of a normal bent partition yields a bent partition
(Section 3, lines 491–492). -/
theorem IsNormalBentPartition.isBentPartition_union {n : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {U : Set (Fin n → ZMod 2)} {A : ι → Set (Fin n → ZMod 2)}
    (h : IsNormalBentPartition U A) (i₀ : ι) :
    IsBentPartition (fun i ↦ if i = i₀ then U ∪ A i₀ else A i) := by
  classical
  rcases isNormalBentPartition_iff.mp h with
    ⟨heven, hdisj, hUdisj, huniv, _, hAne, hbent⟩
  let A' : ι → Set (Fin n → ZMod 2) := fun i ↦ if i = i₀ then U ∪ A i₀ else A i
  have hA'i₀ : A' i₀ = U ∪ A i₀ := ite_eq_left_iff.mpr fun h ↦ (h rfl).elim
  have hA'ne : ∀ {i}, i ≠ i₀ → A' i = A i := fun hi ↦ ite_eq_right_iff.mpr fun h ↦ (hi h).elim
  have hsub : ∀ i, A i ⊆ A' i := fun i ↦ by
    by_cases hi : i = i₀
    · rw [hi, hA'i₀]; exact Set.subset_union_right
    · rw [hA'ne hi]
  have hdisj' : Set.PairwiseDisjoint Set.univ A' := by
    intro i _ j _ hij
    change Disjoint (A' i) (A' j)
    by_cases hi : i = i₀
    · have hj : j ≠ i₀ := fun hji ↦ hij (hi.trans hji.symm)
      rw [hi, hA'i₀, hA'ne hj]
      exact Disjoint.union_left (hUdisj j)
        (hdisj (Set.mem_univ i₀) (Set.mem_univ j) (Ne.symm hj))
    · by_cases hj : j = i₀
      · rw [hA'ne hi, hj, hA'i₀]
        exact Disjoint.union_right (hUdisj i).symm
          (hdisj (Set.mem_univ i) (Set.mem_univ i₀) (hj ▸ hij))
      · rw [hA'ne hi, hA'ne hj]
        exact hdisj (Set.mem_univ i) (Set.mem_univ j) hij
  have huniv' : (⋃ i, A' i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases (huniv ▸ Set.mem_univ x : x ∈ U ∪ ⋃ i, A i) with hxU | hxA
    · exact ⟨i₀, hA'i₀ ▸ Or.inl hxU⟩
    · rcases Set.mem_iUnion.mp hxA with ⟨i, hxi⟩
      exact ⟨i, hsub i hxi⟩
  have hne' : ∀ i, (A' i).Nonempty := fun i ↦ (hAne i).mono (hsub i)
  refine isBentPartition_iff.mpr ⟨heven, hdisj', huniv', hne', fun f ⟨S, hS_card, hsupp⟩ ↦ ?_⟩
  have hmem_supp : ∀ x : Fin n → ZMod 2, f x = 1 ↔ ∃ i ∈ S, x ∈ A' i := fun x ↦ by
    have h := Set.ext_iff.mp hsupp x
    change (x ∈ {x | f x = 1}) ↔ x ∈ ⋃ i ∈ S, A' i at h
    simpa only [Set.mem_ofPred_eq, Set.mem_iUnion₂, exists_prop] using h
  refine hbent f ⟨if i₀ ∈ S then 1 else 0, S, hS_card, ?_, ?_, ?_⟩
  · intro x hxU
    by_cases hi₀ : i₀ ∈ S
    · rw [ite_eq_left_iff.mpr fun h ↦ (h hi₀).elim, hmem_supp]
      exact ⟨i₀, hi₀, hA'i₀ ▸ Or.inl hxU⟩
    · rw [ite_eq_right_iff.mpr fun h ↦ (hi₀ h).elim]
      refine (zmod2_cases_bp (f x)).resolve_right fun h1 ↦ ?_
      rcases (hmem_supp x).mp h1 with ⟨j, hjS, hxj⟩
      have hj_ne : j ≠ i₀ := fun hji₀ ↦ hi₀ (hji₀ ▸ hjS)
      rw [hA'ne hj_ne] at hxj
      exact Set.disjoint_left.mp (hUdisj j) hxU hxj
  · intro i hiS x hxi
    exact (hmem_supp x).mpr ⟨i, hiS, hsub i hxi⟩
  · intro i hiS x hxi
    refine (zmod2_cases_bp (f x)).resolve_right fun h1 ↦ ?_
    rcases (hmem_supp x).mp h1 with ⟨j, hjS, hxj⟩
    have hji : j ≠ i := fun heq ↦ hiS (heq ▸ hjS)
    exact Set.disjoint_left.mp (hdisj' (Set.mem_univ j) (Set.mem_univ i) hji) hxj (hsub i hxi)

/-! ### 3. `ℤ_{2^k}`-Bent Functions from Normal Bent Partitions (`\cite[Theorem 6]{nuwi22}`) -/

private lemma sum_neg_one_pow_dotProduct_int {n : ℕ} {u : Fin n → ZMod 2} (hu : u ≠ 0) :
    ∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (u ⬝ᵥ x).val = 0 := by
  obtain ⟨i, hi⟩ : ∃ i : Fin n, u i ≠ 0 := by
    by_contra hall; push Not at hall; exact hu (funext hall)
  have huv : u ⬝ᵥ Pi.single i 1 = 1 := by
    simp [(zmod2_cases_bp (u i)).resolve_left hi]
  let S : ℤ := ∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (u ⬝ᵥ x).val
  have hneg : S = -S := by
    calc S = ∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (u ⬝ᵥ (x + Pi.single i 1)).val :=
          (Equiv.sum_comp (Equiv.addRight (Pi.single i 1)) _).symm
      _ = ∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (u ⬝ᵥ x).val * (-1 : ℤ) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [dotProduct_add, huv]
            rcases zmod2_cases_bp (u ⬝ᵥ x) with h0 | h1
            · rw [h0, zero_add, ZMod.val_zero, ZMod.val_one]; norm_num
            · rw [h1, show (1 : ZMod 2) + 1 = 0 by decide, ZMod.val_zero, ZMod.val_one]; norm_num
      _ = -S := by rw [← Finset.sum_mul, mul_neg_one]
  omega

private lemma norm_stdAddChar_twoPow {k : ℕ} (t : ZMod (2 ^ k)) :
    ‖ZMod.stdAddChar t‖ = 1 := by
  rw [← zetaTwoPow_pow_val_eq_stdAddChar, norm_pow,
    Complex.norm_eq_one_of_pow_eq_one (isPrimitiveRoot_zetaTwoPow k).pow_eq_one (by positivity),
    one_pow]

private lemma sum_fin_stdAddChar_mul_eq_zero {k : ℕ} {c : ZMod (2 ^ k)} (hc : c ≠ 0) :
    ∑ j : Fin (2 ^ k), ZMod.stdAddChar (c * (j.val : ZMod (2 ^ k))) = 0 := by
  have hbij : Function.Bijective (fun j : Fin (2 ^ k) ↦ (j.val : ZMod (2 ^ k))) := by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨fun j₁ j₂ heq ↦ ?_, by simp⟩
    have hv₁ := congrArg ZMod.val heq
    rw [ZMod.val_natCast_of_lt j₁.isLt, ZMod.val_natCast_of_lt j₂.isLt] at hv₁
    exact Fin.ext hv₁
  refine (Fintype.sum_equiv (Equiv.ofBijective _ hbij)
    (fun j : Fin (2 ^ k) ↦ ZMod.stdAddChar (c * (j.val : ZMod (2 ^ k))))
    (fun y : ZMod (2 ^ k) ↦ ZMod.stdAddChar (c * y)) fun _ ↦ rfl).trans ?_
  exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar (2 ^ k) hc)

private lemma partition_sum_eq {n k : ℕ} {M : Type*} [AddCommMonoid M]
    {U : Set (Fin n → ZMod 2)} {A : Fin (2 ^ k) → Set (Fin n → ZMod 2)}
    (hdisj : Set.PairwiseDisjoint Set.univ A) (hUdisj : ∀ j, Disjoint U (A j))
    (huniv : U ∪ (⋃ j, A j) = Set.univ)
    (Ufin : Finset (Fin n → ZMod 2)) (Afin : Fin (2 ^ k) → Finset (Fin n → ZMod 2))
    (hUfin : ∀ x, x ∈ Ufin ↔ x ∈ U) (hAfin : ∀ j x, x ∈ Afin j ↔ x ∈ A j)
    (φ : (Fin n → ZMod 2) → M) :
    ∑ x : Fin n → ZMod 2, φ x =
      (∑ x ∈ Ufin, φ x) + ∑ j : Fin (2 ^ k), ∑ x ∈ Afin j, φ x := by
  classical
  have hU_disj_all : Disjoint Ufin (Finset.univ.biUnion Afin) := by
    rw [Finset.disjoint_left]
    intro x hxU hxA
    rcases Finset.mem_biUnion.mp hxA with ⟨j, -, hxj⟩
    exact Set.disjoint_left.mp (hUdisj j) ((hUfin x).mp hxU) ((hAfin j x).mp hxj)
  have hcover : Ufin ∪ Finset.univ.biUnion Afin = Finset.univ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true,
      hUfin x, hAfin]
    simpa only [Set.mem_union, Set.mem_iUnion] using (huniv ▸ Set.mem_univ x : x ∈ U ∪ ⋃ j, A j)
  have hA_disj : (Set.univ : Set (Fin (2 ^ k))).PairwiseDisjoint Afin := by
    intro j₁ _ j₂ _ hne
    change Disjoint (Afin j₁) (Afin j₂)
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    exact Set.disjoint_left.mp (hdisj (Set.mem_univ j₁) (Set.mem_univ j₂) hne)
      ((hAfin j₁ x).mp hx₁) ((hAfin j₂ x).mp hx₂)
  rw [← hcover, Finset.sum_union hU_disj_all,
    Finset.sum_biUnion (fun _ _ _ _ h ↦ hA_disj (Set.mem_univ _) (Set.mem_univ _) h)]

/-- **Proposition 3.3 (`\cite[Theorem 6]{nuwi22}`, lines 496–498)**: if `{U, A₀, …, A_{2^k - 1}}`
is a normal bent partition of `𝔽₂ⁿ`, then any generalized Boolean function `f : 𝔽₂ⁿ → ℤ_{2^k}`
constant on `U` and equal to `j` on `A_j` is `ℤ_{2^k}`-bent. -/
theorem IsNormalBentPartition.isMvZ2kBent {n k : ℕ}
    {U : Set (Fin n → ZMod 2)} {A : Fin (2 ^ k) → Set (Fin n → ZMod 2)}
    (h : IsNormalBentPartition U A) (u₀ : ZMod (2 ^ k))
    {f : (Fin n → ZMod 2) → ZMod (2 ^ k)}
    (hfU : ∀ x ∈ U, f x = u₀)
    (hfA : ∀ j : Fin (2 ^ k), ∀ x ∈ A j, f x = (j.val : ZMod (2 ^ k))) :
    IsMvZ2kBent f := by
  classical
  rcases isNormalBentPartition_iff.mp h with
    ⟨heven, hdisj, hUdisj, huniv, hUne, hAne, hbent⟩
  have hk : 1 ≤ k := by by_contra hk0; have h0 : k = 0 := (by omega); subst h0; simp at heven
  let K' : ℕ := 2 ^ (k - 1)
  have h2K' : 2 ^ k = 2 * K' := by rw [← pow_succ', Nat.sub_add_cancel hk]
  have hK'_pos : 0 < K' := by positivity
  obtain ⟨S₀, -, hS₀_card⟩ := Finset.exists_subset_card_eq
    (by rw [Finset.card_univ, Fintype.card_fin]; omega :
      K' ≤ #(Finset.univ : Finset (Fin (2 ^ k))))
  let mkTest : ZMod 2 → Finset (Fin (2 ^ k)) → (Fin n → ZMod 2) → ZMod 2 :=
    fun u₁ S x ↦ if x ∈ U then u₁ else if ∃ j ∈ S, x ∈ A j then 1 else 0
  have hmkTest_bent : ∀ (u₁ : ZMod 2) (S : Finset (Fin (2 ^ k))), #S = K' →
      IsMultivariateBent (mkTest u₁ S) := fun u₁ S hS ↦ by
    refine hbent (mkTest u₁ S) ⟨u₁, S, by rw [hS, Fintype.card_fin, h2K']; ring,
      fun x hxU ↦ by simp [mkTest, hxU], fun j hjS x hxj ↦ ?_, fun j hjS x hxj ↦ ?_⟩
    · have hxU : x ∉ U := fun hxU ↦ Set.disjoint_left.mp (hUdisj j) hxU hxj
      have hex : ∃ j ∈ S, x ∈ A j := ⟨j, hjS, hxj⟩
      simp [mkTest, hxU, hex]
    · have hxU : x ∉ U := fun hxU ↦ Set.disjoint_left.mp (hUdisj j) hxU hxj
      have hnex : ¬ ∃ j' ∈ S, x ∈ A j' := fun ⟨j', hj'S, hxj'⟩ ↦
        Set.disjoint_left.mp (hdisj (Set.mem_univ j') (Set.mem_univ j)
          (fun heq ↦ hjS (heq ▸ hj'S))) hxj' hxj
      simp [mkTest, hxU, hnex]
  have hn_even : Even n := (hmkTest_bent 0 S₀ hS₀_card).even
  have hn_pos : 1 ≤ n := by
    obtain ⟨xU, hxU⟩ := hUne
    let j₀ : Fin (2 ^ k) := ⟨0, by positivity⟩
    obtain ⟨xA, hxA⟩ := hAne j₀
    have hcard : 2 ≤ Fintype.card (Fin n → ZMod 2) := Fintype.one_lt_card_iff.mpr
      ⟨xU, xA, fun heq ↦ Set.disjoint_left.mp (hUdisj j₀) hxU (heq ▸ hxA)⟩
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin] at hcard
    by_contra hn0; have h0 : n = 0 := (by omega); subst h0; simp at hcard
  rcases hn_even with ⟨m, hm_eq⟩
  have hm_two : n = 2 * m := by omega
  have hm_pos : 1 ≤ m := by omega
  let M : ℤ := 2 ^ (m - 1)
  have hM_pos : 0 < M := by positivity
  have h2M : (2 : ℤ) ^ m = 2 * M := by rw [← pow_succ', Nat.sub_add_cancel hm_pos]
  rw [isMvZ2kBent_iff]
  intro c hc u
  let Ufin : Finset (Fin n → ZMod 2) := Finset.univ.filter (fun x ↦ x ∈ U)
  let Afin : Fin (2 ^ k) → Finset (Fin n → ZMod 2) :=
    fun j ↦ Finset.univ.filter (fun x ↦ x ∈ A j)
  have hUfin : ∀ x, x ∈ Ufin ↔ x ∈ U := fun _ ↦
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  have hAfin : ∀ j x, x ∈ Afin j ↔ x ∈ A j := fun _ _ ↦
    Finset.mem_filter.trans (and_iff_right (Finset.mem_univ _))
  let σU : ℤ := ∑ x ∈ Ufin, (-1 : ℤ) ^ (u ⬝ᵥ x).val
  let σ : Fin (2 ^ k) → ℤ := fun j ↦ ∑ x ∈ Afin j, (-1 : ℤ) ^ (u ⬝ᵥ x).val
  have hpow2 : (2 : ℝ) ^ (((2 * m : ℕ) : ℝ) / 2) = (2 : ℝ) ^ m := by
    rw [show ((2 * m : ℕ) : ℝ) / 2 = (m : ℝ) by push_cast; ring, Real.rpow_natCast]
  have hH_eq : mvGenHadamard f c u =
      (σU : ℂ) * ZMod.stdAddChar (c * u₀) +
        ∑ j : Fin (2 ^ k), (σ j : ℂ) * ZMod.stdAddChar (c * (j.val : ZMod (2 ^ k))) := by
    rw [mvGenHadamard_apply, partition_sum_eq hdisj hUdisj huniv Ufin Afin hUfin hAfin]
    congr 1
    · have hUterm : (∑ x ∈ Ufin, (zetaTwoPow k) ^ (c.val * (f x).val) * (-1 : ℂ) ^ (u ⬝ᵥ x).val) =
          ∑ x ∈ Ufin, ZMod.stdAddChar (c * u₀) * ((-1 : ℤ) ^ (u ⬝ᵥ x).val : ℂ) :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [hfU x ((hUfin x).mp hx), zetaTwoPow_pow_val_mul_val_eq_stdAddChar]
          push_cast; rfl
      rw [hUterm, ← Finset.mul_sum, mul_comm]; congr 1; simp [σU]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hAterm : (∑ x ∈ Afin j, (zetaTwoPow k) ^ (c.val * (f x).val) *
            (-1 : ℂ) ^ (u ⬝ᵥ x).val) =
          ∑ x ∈ Afin j, ZMod.stdAddChar (c * (j.val : ZMod (2 ^ k))) *
            ((-1 : ℤ) ^ (u ⬝ᵥ x).val : ℂ) :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [hfA j x ((hAfin j x).mp hx), zetaTwoPow_pow_val_mul_val_eq_stdAddChar]
          push_cast; rfl
      rw [hAterm, ← Finset.mul_sum, mul_comm]; congr 1; simp [σ]
  let D : Finset (Fin (2 ^ k)) → ℤ := fun S ↦ (∑ j ∈ Sᶜ, σ j) - ∑ j ∈ S, σ j
  have hwalsh_test : ∀ (u₁ : ZMod 2) (S : Finset (Fin (2 ^ k))), #S = K' →
      ((-1 : ℤ) ^ u₁.val * σU + D S) ^ 2 = (2 * M) ^ 2 := fun u₁ S hS ↦ by
    have hb := (hmkTest_bent u₁ S hS) u
    have hval : multivariateWalsh (mkTest u₁ S) u =
        ((((-1 : ℤ) ^ u₁.val * σU + D S : ℤ)) : ℂ) := by
      rw [multivariateWalsh_def, partition_sum_eq hdisj hUdisj huniv Ufin Afin hUfin hAfin]
      have hU_sum : (∑ x ∈ Ufin, (-1 : ℂ) ^ (mkTest u₁ S x + u ⬝ᵥ x).val) =
          ((((-1 : ℤ) ^ u₁.val * σU : ℤ)) : ℂ) := by
        have ht : ∀ x ∈ Ufin, (-1 : ℂ) ^ (mkTest u₁ S x + u ⬝ᵥ x).val =
            ((-1 : ℂ) ^ u₁.val) * ((-1 : ℤ) ^ (u ⬝ᵥ x).val : ℂ) := fun x hx ↦ by
          rw [show mkTest u₁ S x = u₁ by simp [mkTest, (hUfin x).mp hx], neg_one_pow_zmod2_add_bp]
          push_cast; rfl
        rw [Finset.sum_congr rfl ht, ← Finset.mul_sum]; simp [σU]
      have hA_sum : ∀ j : Fin (2 ^ k),
          (∑ x ∈ Afin j, (-1 : ℂ) ^ (mkTest u₁ S x + u ⬝ᵥ x).val) =
            if j ∈ S then -(σ j : ℂ) else (σ j : ℂ) := fun j ↦ by
        have hmkA : ∀ x ∈ Afin j, (-1 : ℂ) ^ (mkTest u₁ S x + u ⬝ᵥ x).val =
            (if j ∈ S then (-1 : ℂ) else 1) * ((-1 : ℤ) ^ (u ⬝ᵥ x).val : ℂ) := fun x hx ↦ by
          have hxj := (hAfin j x).mp hx
          have hxU : x ∉ U := fun hxU ↦ Set.disjoint_left.mp (hUdisj j) hxU hxj
          by_cases hj : j ∈ S
          · have hex : ∃ j' ∈ S, x ∈ A j' := ⟨j, hj, hxj⟩
            rw [show mkTest u₁ S x = 1 by simp [mkTest, hxU, hex], neg_one_pow_zmod2_add_bp,
              ZMod.val_one, pow_one, ite_eq_left_iff.mpr fun h ↦ (h hj).elim]; push_cast; rfl
          · have hnex : ¬ ∃ j' ∈ S, x ∈ A j' := fun ⟨j', hj'S, hxj'⟩ ↦
              Set.disjoint_left.mp (hdisj (Set.mem_univ j') (Set.mem_univ j)
                (fun heq ↦ hj (heq ▸ hj'S))) hxj' hxj
            rw [show mkTest u₁ S x = 0 by simp [mkTest, hxU, hnex], neg_one_pow_zmod2_add_bp,
              ZMod.val_zero, pow_zero, one_mul, ite_eq_right_iff.mpr fun h ↦ (hj h).elim]
            push_cast; ring
        rw [Finset.sum_congr rfl hmkA, ← Finset.mul_sum]
        by_cases hj : j ∈ S <;> simp [hj, σ]
      have hSp : (∑ j ∈ S, if j ∈ S then -(σ j : ℂ) else (σ j : ℂ)) = -∑ j ∈ S, (σ j : ℂ) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ (h hj).elim
      have hScp : (∑ j ∈ Sᶜ, if j ∈ S then -(σ j : ℂ) else (σ j : ℂ)) =
          ∑ j ∈ Sᶜ, (σ j : ℂ) :=
        Finset.sum_congr rfl fun j hj ↦
          ite_eq_right_iff.mpr fun h ↦ ((Finset.mem_compl.mp hj) h).elim
      rw [hU_sum, Finset.sum_congr rfl fun j _ ↦ hA_sum j,
        ← Finset.sum_add_sum_compl S, hSp, hScp]
      simp only [D, Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_sub, Int.cast_sum]
      ring
    rw [hval, Complex.norm_intCast, hm_two, hpow2] at hb
    have hsq_real : ((((-1 : ℤ) ^ u₁.val * σU + D S : ℤ) : ℝ)) ^ 2 = ((2 : ℝ) ^ m) ^ 2 := by
      rw [← sq_abs, hb]
    rw [← h2M]; exact_mod_cast hsq_real
  have hprod_zero : ∀ S : Finset (Fin (2 ^ k)), #S = K' → σU = 0 ∨ D S = 0 := fun S hS ↦ by
    have h0 := hwalsh_test 0 S hS; have h1 := hwalsh_test 1 S hS
    rw [ZMod.val_zero, pow_zero, one_mul] at h0; rw [ZMod.val_one, pow_one, neg_one_mul] at h1
    exact (mul_eq_zero.mp (by linarith : 4 * σU * D S = 0)).imp (fun h4 ↦ by omega) id
  have hnorm_target : ∀ s : ℤ, |s| = 2 * M → ‖(s : ℂ)‖ = (2 : ℝ) ^ ((n : ℝ) / 2) := fun s hs ↦ by
    rw [Complex.norm_intCast, hm_two, hpow2,
      show |(s : ℝ)| = ((2 * M : ℤ) : ℝ) by exact_mod_cast hs, ← h2M]
    push_cast; rfl
  have hswap_pair : ∀ j₁ j₂ : Fin (2 ^ k), j₁ ≠ j₂ → ∃ T : Finset (Fin (2 ^ k)),
      j₁ ∉ T ∧ j₂ ∉ T ∧ #(insert j₁ T) = K' ∧ #(insert j₂ T) = K' := fun j₁ j₂ hne ↦ by
    have hsub_le : K' - 1 ≤ #((Finset.univ.erase j₁).erase j₂) := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hne, Finset.mem_univ _⟩),
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; omega
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hsub_le
    have hj₁ : j₁ ∉ T := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hT_sub h)).2).1 rfl
    have hj₂ : j₂ ∉ T := fun h ↦ (Finset.mem_erase.mp (hT_sub h)).1 rfl
    exact ⟨T, hj₁, hj₂, by rw [Finset.card_insert_of_notMem hj₁, hT_card]; omega,
      by rw [Finset.card_insert_of_notMem hj₂, hT_card]; omega⟩
  by_cases hU0 : σU = 0
  · have hu_ne : u ≠ 0 := by
      intro hu0; subst hu0
      have hU_card : σU = #(Ufin) := by simp [σU]
      obtain ⟨x₀, hx₀⟩ := hUne
      have hpos : 0 < #(Ufin) := Finset.card_pos.mpr ⟨x₀, (hUfin x₀).mpr hx₀⟩
      omega
    have hsum_all : ∑ j : Fin (2 ^ k), σ j = 0 := by
      have htot : σU + ∑ j : Fin (2 ^ k), σ j = ∑ x : Fin n → ZMod 2, (-1 : ℤ) ^ (u ⬝ᵥ x).val :=
        (partition_sum_eq hdisj hUdisj huniv Ufin Afin hUfin hAfin
          (fun x ↦ (-1 : ℤ) ^ (u ⬝ᵥ x).val)).symm
      rw [hU0, zero_add, sum_neg_one_pow_dotProduct_int hu_ne] at htot
      exact htot
    have hsum_S : ∀ S : Finset (Fin (2 ^ k)), #S = K' →
        ∑ j ∈ S, σ j = M ∨ ∑ j ∈ S, σ j = -M := fun S hS ↦ by
      have h0 := hwalsh_test 0 S hS
      rw [hU0, mul_zero, zero_add] at h0
      have hD_eq : D S = -2 * ∑ j ∈ S, σ j := by
        dsimp only [D]
        have hsplit : (∑ j ∈ S, σ j) + (∑ j ∈ Sᶜ, σ j) = 0 := by
          rw [Finset.sum_add_sum_compl]; exact hsum_all
        linarith
      rw [hD_eq] at h0
      exact sq_eq_sq_iff_eq_or_eq_neg.mp (by nlinarith : (∑ j ∈ S, σ j) ^ 2 = M ^ 2)
    by_cases hk1 : k = 1
    · subst hk1
      have hc1 : c = 1 := by fin_cases c <;> [exact absurd rfl hc; rfl]
      have huniv2 : (Finset.univ : Finset (Fin (2 ^ 1))) = {0, 1} := by decide
      have h01 : σ 0 + σ 1 = 0 := by
        rw [← hsum_all, huniv2, Finset.sum_pair (by decide : (0 : Fin (2 ^ 1)) ≠ 1)]
      have hσ0 := hsum_S {0} (by simp [K'])
      simp only [Finset.sum_singleton] at hσ0
      have hH_val : mvGenHadamard f c u = (2 * σ 0 : ℂ) := by
        rw [hH_eq, hU0, Int.cast_zero, zero_mul, zero_add, hc1, huniv2,
          Finset.sum_pair (by decide : (0 : Fin (2 ^ 1)) ≠ 1)]
        have h0_char : ZMod.stdAddChar
            ((1 : ZMod (2 ^ 1)) * ((0 : Fin (2 ^ 1)).val : ZMod (2 ^ 1))) = 1 := by simp
        have h1_char : ZMod.stdAddChar
            ((1 : ZMod (2 ^ 1)) * ((1 : Fin (2 ^ 1)).val : ZMod (2 ^ 1))) = -1 := by
          rw [← zetaTwoPow_pow_val_mul_val_eq_stdAddChar, zetaTwoPow_one,
            show ZMod.val (1 : ZMod (2 ^ 1)) = 1 by decide,
            show ZMod.val ((1 : Fin (2 ^ 1)).val : ZMod (2 ^ 1)) = 1 by decide, mul_one, pow_one]
        rw [h0_char, h1_char, show σ 1 = -σ 0 by omega]
        push_cast; ring
      rw [hH_val, show (2 * σ 0 : ℂ) = ((2 * σ 0 : ℤ) : ℂ) by push_cast; rfl]
      apply hnorm_target
      rcases hσ0 with hM | hM
      · rw [hM]; exact abs_of_pos (by linarith [hM_pos])
      · rw [hM, show (2 : ℤ) * -M = -(2 * M) by ring, abs_neg]
        exact abs_of_pos (by linarith [hM_pos])
    · have hk2 : 2 ≤ k := by omega
      have hK'2 : 2 ≤ K' := by
        simpa [K'] using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ k - 1)
      have hdiff : ∀ j₁ j₂ : Fin (2 ^ k),
          σ j₁ - σ j₂ = 0 ∨ σ j₁ - σ j₂ = 2 * M ∨ σ j₁ - σ j₂ = -(2 * M) := fun j₁ j₂ ↦ by
        by_cases heq : j₁ = j₂
        · left; rw [heq, sub_self]
        · obtain ⟨T, hj₁, hj₂, hS1, hS2⟩ := hswap_pair j₁ j₂ heq
          have hs1 := hsum_S (insert j₁ T) hS1
          have hs2 := hsum_S (insert j₂ T) hS2
          rw [Finset.sum_insert hj₁] at hs1; rw [Finset.sum_insert hj₂] at hs2
          rcases hs1 with h1 | h1 <;> rcases hs2 with h2 | h2 <;> omega
      let a : ℤ := Finset.univ.inf' Finset.univ_nonempty σ
      let b : ℤ := Finset.univ.sup' Finset.univ_nonempty σ
      obtain ⟨j_min, -, hj_min⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty σ
      obtain ⟨j_max, -, hj_max⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty σ
      have ha_eq : σ j_min = a := hj_min.symm
      have hb_att : σ j_max = b := hj_max.symm
      have ha_le : ∀ j, a ≤ σ j := fun j ↦ Finset.inf'_le σ (Finset.mem_univ j)
      have hle_b : ∀ j, σ j ≤ b := fun j ↦ Finset.le_sup' σ (Finset.mem_univ j)
      have hab_lt : a < b := by
        rcases lt_or_eq_of_le (hb_att ▸ ha_le j_max) with hlt | heq
        · exact hlt
        · exfalso
          have hconst : ∀ j, σ j = a := fun j ↦ by linarith [ha_le j, hle_b j]
          have ha0 : a = 0 := (mul_eq_zero.mp (by simpa [hconst] using hsum_all :
            (2 ^ k : ℤ) * a = 0)).resolve_left (by positivity)
          have h0 : ∑ j ∈ S₀, σ j = 0 := Finset.sum_eq_zero fun j _ ↦ by rw [hconst j, ha0]
          rcases hsum_S S₀ hS₀_card with hM | hM <;> omega
      have hb_eq : b = a + 2 * M := by
        have hd := hdiff j_max j_min; rw [hb_att, ha_eq] at hd
        rcases hd with h0 | h2p | h2n <;> omega
      have hval_ab : ∀ j : Fin (2 ^ k), σ j = a ∨ σ j = b := fun j ↦ by
        have hd := hdiff j j_min; rw [ha_eq] at hd
        have h1 := ha_le j; have h2 := hle_b j
        rcases hd with h0 | h2p | h2n <;> omega
      let P : Finset (Fin (2 ^ k)) := Finset.univ.filter (fun j ↦ σ j = b)
      let Q : Finset (Fin (2 ^ k)) := Finset.univ.filter (fun j ↦ σ j = a)
      have hPQ_disj : Disjoint P Q := Finset.disjoint_left.mpr fun j hjP hjQ ↦ by
        have h1 := (Finset.mem_filter.mp hjP).2; have h2 := (Finset.mem_filter.mp hjQ).2; omega
      have hPQ_card : #P + #Q = 2 * K' := by
        rw [← Finset.card_union_of_disjoint hPQ_disj,
          show P ∪ Q = Finset.univ by
            ext j; simp only [P, Q, mem_union, mem_filter, mem_univ, true_and, iff_true]
            exact (hval_ab j).symm,
          Finset.card_univ, Fintype.card_fin, h2K']
      have hPQ_one : #P = 1 ∨ #Q = 1 := by
        by_contra hboth
        have hP1 : 1 ≤ #P :=
          Finset.card_pos.mpr ⟨j_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb_att⟩⟩
        have hQ1 : 1 ≤ #Q :=
          Finset.card_pos.mpr ⟨j_min, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_eq⟩⟩
        let r : ℕ := max 0 (K' - #Q)
        have hchoose : ∀ t : ℕ, t ≤ 2 → ∃ S : Finset (Fin (2 ^ k)), #S = K' ∧
            ∑ j ∈ S, σ j = (K' : ℤ) * a + ((r : ℤ) + (t : ℤ)) * (2 * M) := fun t ht ↦ by
          obtain ⟨Pt, hPt_sub, hPt_card⟩ := Finset.exists_subset_card_eq (by omega : r + t ≤ #P)
          obtain ⟨Qt, hQt_sub, hQt_card⟩ :=
            Finset.exists_subset_card_eq (by omega : K' - (r + t) ≤ #Q)
          have hdisj_t : Disjoint Pt Qt := hPQ_disj.mono hPt_sub hQt_sub
          refine ⟨Pt ∪ Qt,
            by rw [Finset.card_union_of_disjoint hdisj_t, hPt_card, hQt_card]; omega, ?_⟩
          rw [Finset.sum_union hdisj_t,
            Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp (hPt_sub hj)).2,
            Finset.sum_congr rfl fun j hj ↦ (Finset.mem_filter.mp (hQt_sub hj)).2,
            Finset.sum_const, Finset.sum_const, hPt_card, hQt_card, nsmul_eq_mul, nsmul_eq_mul,
            Int.ofNat_sub (by omega : r + t ≤ K'), Nat.cast_add, hb_eq]; ring
        obtain ⟨S0, hS0c, hS0s⟩ := hchoose 0 (by omega)
        obtain ⟨S2, hS2c, hS2s⟩ := hchoose 2 (by omega)
        have hd : (∑ j ∈ S2, σ j) - (∑ j ∈ S0, σ j) = 4 * M := by
          rw [hS2s, hS0s]; simp only [Nat.cast_zero, Nat.cast_ofNat]; ring
        rcases hsum_S S0 hS0c with h0 | h0 <;> rcases hsum_S S2 hS2c with h2 | h2 <;>
          linarith [hM_pos]
      have hspike_side : ∀ (R : Finset (Fin (2 ^ k))) (v₀ v₁ : ℤ),
          #R = 1 → (∀ j ∈ R, σ j = v₁) → (∀ j ∉ R, σ j = v₀) →
          (v₁ - v₀ = 2 * M ∨ v₁ - v₀ = -(2 * M)) →
          ∃ (A₀ s : ℤ) (j_star : Fin (2 ^ k)), (s = 2 * M ∨ s = -(2 * M)) ∧
            ∀ j : Fin (2 ^ k), σ j = A₀ + if j = j_star then s else 0 :=
        fun R v₀ v₁ hR1 hR hRc hs ↦ by
          obtain ⟨j_star, hj_eq⟩ := Finset.card_eq_one.mp hR1
          refine ⟨v₀, v₁ - v₀, j_star, hs, fun j ↦ ?_⟩
          by_cases hj : j = j_star
          · subst hj; rw [hR j (hj_eq ▸ Finset.mem_singleton_self j)]; simp
          · rw [hRc j (by rw [hj_eq, Finset.mem_singleton]; exact hj)]; simp [hj]
      obtain ⟨A₀, s, j_star, hs_eq, hσ_eq⟩ : ∃ (A₀ s : ℤ) (j_star : Fin (2 ^ k)),
          (s = 2 * M ∨ s = -(2 * M)) ∧
          ∀ j : Fin (2 ^ k), σ j = A₀ + if j = j_star then s else 0 := by
        rcases hPQ_one with hP1 | hQ1
        · exact hspike_side P a b hP1 (fun j hj ↦ (Finset.mem_filter.mp hj).2)
            (fun j hj ↦ (hval_ab j).resolve_right fun hb ↦
              hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩)) (Or.inl (by linarith))
        · exact hspike_side Q b a hQ1 (fun j hj ↦ (Finset.mem_filter.mp hj).2)
            (fun j hj ↦ (hval_ab j).resolve_left fun ha ↦
              hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩)) (Or.inr (by linarith))
      have hH_val : mvGenHadamard f c u =
          (s : ℂ) * ZMod.stdAddChar (c * (j_star.val : ZMod (2 ^ k))) := by
        rw [hH_eq, hU0, Int.cast_zero, zero_mul, zero_add]
        have hterm : ∀ j : Fin (2 ^ k),
            (σ j : ℂ) * ZMod.stdAddChar (c * (j.val : ZMod (2 ^ k))) =
              (A₀ : ℂ) * ZMod.stdAddChar (c * (j.val : ZMod (2 ^ k))) +
                (if j = j_star then (s : ℂ) * ZMod.stdAddChar (c * (j.val : ZMod (2 ^ k)))
                  else 0) := fun j ↦ by
          rw [hσ_eq j]; by_cases hj : j = j_star <;> simp [hj, add_mul]
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_add_distrib, ← Finset.mul_sum,
          Finset.sum_ite_eq', sum_fin_stdAddChar_mul_eq_zero hc, mul_zero, zero_add]
        simp
      rw [hH_val, norm_mul, norm_stdAddChar_twoPow, mul_one]
      apply hnorm_target
      rcases hs_eq with rfl | rfl
      · exact abs_of_pos (by linarith [hM_pos])
      · rw [abs_neg]; exact abs_of_pos (by linarith [hM_pos])
  · have hD_zero : ∀ S : Finset (Fin (2 ^ k)), #S = K' → D S = 0 :=
      fun S hS ↦ (hprod_zero S hS).resolve_left hU0
    have hσU_sq : σU ^ 2 = (2 * M) ^ 2 := by
      have h0 := hwalsh_test 0 S₀ hS₀_card
      rw [ZMod.val_zero, pow_zero, one_mul, hD_zero S₀ hS₀_card, add_zero] at h0; exact h0
    have hσU_abs : |σU| = 2 * M := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hσU_sq with hpos | hneg
      · rw [hpos]; exact abs_of_pos (by linarith [hM_pos])
      · rw [hneg, abs_neg]; exact abs_of_pos (by linarith [hM_pos])
    have hσ_const : ∀ j₁ j₂ : Fin (2 ^ k), σ j₁ = σ j₂ := fun j₁ j₂ ↦ by
      by_cases heq : j₁ = j₂
      · rw [heq]
      · obtain ⟨T, hj₁, hj₂, hS1, hS2⟩ := hswap_pair j₁ j₂ heq
        have hsum_eq : ∀ S : Finset (Fin (2 ^ k)), D S = 0 →
            2 * ∑ j ∈ S, σ j = ∑ j : Fin (2 ^ k), σ j := fun S hD ↦ by
          have := Finset.sum_add_sum_compl S σ; dsimp only [D] at hD; linarith
        have heq_sum := (hsum_eq _ (hD_zero _ hS1)).trans (hsum_eq _ (hD_zero _ hS2)).symm
        rw [Finset.sum_insert hj₁, Finset.sum_insert hj₂] at heq_sum; omega
    let j₀ : Fin (2 ^ k) := ⟨0, by positivity⟩
    have hsum_j :
        (∑ j : Fin (2 ^ k), (σ j : ℂ) * ZMod.stdAddChar (c * (j.val : ZMod (2 ^ k)))) = 0 := by
      simp_rw [hσ_const _ j₀, ← Finset.mul_sum, sum_fin_stdAddChar_mul_eq_zero hc, mul_zero]
    rw [hH_eq, hsum_j, add_zero, norm_mul, norm_stdAddChar_twoPow, mul_one]
    exact hnorm_target σU hσU_abs

/-! ### 4. Desarguesian Spread Construction of Normal Bent Partitions -/

private lemma isAbelianBent_comp_addEquiv {A A' B : Type*}
    [AddCommGroup A] [Fintype A] [AddCommGroup A'] [Fintype A'] [AddCommGroup B] [Finite B]
    (e : A' ≃+ A) (g : A → B) :
    IsAbelianBent (g ∘ e) ↔ IsAbelianBent g := by
  rw [isAbelianBent_iff, isAbelianBent_iff, Fintype.card_congr e.toEquiv]
  let eProd : A' × B ≃+ A × B := AddEquiv.prodCongr e (AddEquiv.refl B)
  refine ⟨fun hg χ ⟨b, hb⟩ ↦ ?_, fun hg χ' ⟨b, hb⟩ ↦ ?_⟩
  · let χ' : AddChar (A' × B) ℂ := χ.compAddMonoidHom eProd.toAddMonoidHom
    have hb' : χ' (0, b) ≠ 1 := by change χ (e 0, b) ≠ 1; rw [map_zero]; exact hb
    have hsum : (∑ x : A, χ (x, g x)) = ∑ x' : A', χ' (x', g (e x')) :=
      (Fintype.sum_equiv e.toEquiv _ _ fun _ ↦ rfl).symm
    rw [hsum]; exact hg χ' ⟨b, hb'⟩
  · let χ : AddChar (A × B) ℂ := χ'.compAddMonoidHom eProd.symm.toAddMonoidHom
    have hb' : χ (0, b) ≠ 1 := by change χ' (e.symm 0, b) ≠ 1; rw [map_zero]; exact hb
    have hsum : (∑ x' : A', χ' (x', g (e x'))) = ∑ x : A, χ (x, g x) :=
      Fintype.sum_equiv e.toEquiv _ _ fun x' ↦ by
        change χ' (x', g (e x')) = χ' (e.symm (e x'), g (e x')); rw [e.symm_apply_apply]
    simp only [Function.comp_apply]; rw [hsum]; exact hg χ ⟨b, hb'⟩

private lemma isMultivariateBent_comp_linearEquiv_iff_isBivariateBent
    {E : Type*} [Field E] [Finite E] [Algebra (ZMod 2) E] {n : ℕ}
    (Φ : (Fin n → ZMod 2) ≃ₗ[ZMod 2] E × E) (g : E × E → ZMod 2) :
    IsMultivariateBent (g ∘ Φ) ↔ IsBivariateBent g := by
  let _ := Fintype.ofFinite E
  rw [isMultivariateBent_iff_isAbelianBent, isBivariateBent_iff_isAbelianBent]
  exact isAbelianBent_comp_addEquiv Φ.toAddEquiv g

private lemma sum_neg_one_pow_trace_mul_ne_zero {E : Type*} [Field E] [Fintype E]
    [Algebra (ZMod 2) E] {w : E} (hw : w ≠ 0) :
    (∑ x : E, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (w * x)).val) = 0 := by
  obtain ⟨a, ha⟩ := Algebra.trace_surjective (ZMod 2) E 1
  have hx₁ : Algebra.trace (ZMod 2) E (w * (w⁻¹ * a)) = 1 := by
    rw [← mul_assoc, mul_inv_cancel₀ hw, one_mul, ha]
  set S : ℂ := ∑ x : E, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (w * x)).val
  have hneg : S = -S := by
    calc S = ∑ x : E, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (w * (x + w⁻¹ * a))).val :=
          (Equiv.sum_comp (Equiv.addRight (w⁻¹ * a)) _).symm
      _ = ∑ x : E, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (w * x)).val * (-1 : ℂ) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [mul_add, map_add, neg_one_pow_zmod2_add_bp, hx₁, ZMod.val_one, pow_one]
      _ = -S := by rw [← Finset.sum_mul, mul_neg_one]
  exact (mul_eq_zero.mp (by linear_combination hneg : (2 : ℂ) * S = 0)).resolve_left two_ne_zero

private lemma isBivariateBent_spread {E : Type*} [Field E] [Fintype E] [Algebra (ZMod 2) E]
    {g : E × E → ZMod 2} (u₀ : ZMod 2) (c : E → ZMod 2)
    (hg0 : ∀ y : E, g (0, y) = u₀)
    (hg_ray : ∀ x : E, x ≠ 0 → ∀ t : E, g (x, t * x) = c t)
    (hc_bal : ∑ t : E, (-1 : ℂ) ^ (c t).val = 0) :
    IsBivariateBent g := by
  classical
  rw [isBivariateBent_iff]
  rintro ⟨u, v⟩
  rw [bivariateWalsh_eq_sum, Fintype.sum_prod_type]
  have hnormE : ∀ z : ZMod 2,
      ‖(-1 : ℂ) ^ z.val * (Fintype.card E : ℂ)‖ = (2 : ℝ) ^ Module.finrank (ZMod 2) E :=
    fun z ↦ by
      rw [show (Fintype.card E : ℂ) = (2 : ℂ) ^ Module.finrank (ZMod 2) E by
        rw [card_eq_two_pow_finrank]; push_cast; rfl, norm_mul, norm_pow, norm_neg, norm_one,
        one_pow, one_mul, norm_pow, Complex.norm_ofNat]
  have hsum_tr : ∀ w : E, (∑ x : E, (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E (w * x)).val) =
      if w = 0 then (Fintype.card E : ℂ) else 0 := fun w ↦ by
    by_cases hw : w = 0
    · subst hw; simp
    · rw [ite_eq_right_iff.mpr fun h ↦ (hw h).elim]; exact sum_neg_one_pow_trace_mul_ne_zero hw
  have hzero_term :
      (∑ y : E, (-1 : ℂ) ^ (g (0, y) + Algebra.trace (ZMod 2) E (u * 0 + v * y)).val) =
        (-1 : ℂ) ^ u₀.val * (if v = 0 then (Fintype.card E : ℂ) else 0) := by
    rw [Finset.sum_congr rfl fun y _ ↦ by
        rw [hg0 y, mul_zero, zero_add, neg_one_pow_zmod2_add_bp], ← Finset.mul_sum, hsum_tr v]
  have hnz_term :
      (∑ x ∈ Finset.univ.erase (0 : E),
          ∑ y : E, (-1 : ℂ) ^ (g (x, y) + Algebra.trace (ZMod 2) E (u * x + v * y)).val) =
        ∑ t : E, (-1 : ℂ) ^ (c t).val *
          ((if u + v * t = 0 then (Fintype.card E : ℂ) else 0) - 1) := by
    have hinner : ∀ x ∈ Finset.univ.erase (0 : E),
        (∑ y : E, (-1 : ℂ) ^ (g (x, y) + Algebra.trace (ZMod 2) E (u * x + v * y)).val) =
          ∑ t : E, (-1 : ℂ) ^ (c t).val *
            (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E ((u + v * t) * x)).val := fun x hx ↦ by
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      refine (Fintype.sum_equiv (Equiv.mulRight₀ x hx0) _ _ fun t ↦ ?_).symm
      change (-1 : ℂ) ^ (c t).val *
          (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E ((u + v * t) * x)).val =
        (-1 : ℂ) ^ (g (x, t * x) + Algebra.trace (ZMod 2) E (u * x + v * (t * x))).val
      rw [hg_ray x hx0 t, show u * x + v * (t * x) = (u + v * t) * x by ring,
        neg_one_pow_zmod2_add_bp]
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [← Finset.mul_sum]; congr 1
    have hadd := Finset.add_sum_erase Finset.univ
      (fun x : E ↦ (-1 : ℂ) ^ (Algebra.trace (ZMod 2) E ((u + v * t) * x)).val)
      (Finset.mem_univ (0 : E))
    rw [mul_zero, map_zero, ZMod.val_zero, pow_zero, hsum_tr (u + v * t)] at hadd
    exact eq_sub_of_add_eq' hadd
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : E)), hzero_term, hnz_term,
    show (∑ t : E, (-1 : ℂ) ^ (c t).val *
        ((if u + v * t = 0 then (Fintype.card E : ℂ) else 0) - 1)) =
      ∑ t : E, (-1 : ℂ) ^ (c t).val * (if u + v * t = 0 then (Fintype.card E : ℂ) else 0) by
        simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, hc_bal, sub_zero]]
  by_cases hv : v = 0
  · subst hv
    rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
    have hsum_t : (∑ t : E, (-1 : ℂ) ^ (c t).val *
        (if u + 0 * t = 0 then (Fintype.card E : ℂ) else 0)) = 0 := by
      by_cases hu : u = 0
      · subst hu; simp only [zero_add, zero_mul, ↓reduceIte, ← Finset.sum_mul, hc_bal, zero_mul]
      · simp [hu]
    rw [hsum_t, add_zero]; exact hnormE u₀
  · rw [ite_eq_right_iff.mpr fun h ↦ (hv h).elim, mul_zero, zero_add]
    have hchar : CharP E 2 := charP_of_injective_algebraMap' (ZMod 2) 2
    let t₀ : E := v⁻¹ * u
    have ht₀ : u + v * t₀ = 0 := by
      rw [show v * t₀ = u by dsimp only [t₀]; rw [← mul_assoc, mul_inv_cancel₀ hv, one_mul],
        CharTwo.add_self_eq_zero]
    rw [Finset.sum_eq_single t₀]
    · rw [ite_eq_left_iff.mpr fun h ↦ (h ht₀).elim]; exact hnormE (c t₀)
    · intro t _ hne
      have hnz : u + v * t ≠ 0 := fun h0 ↦ hne <| by
        have hvt : v * t = u := CharTwo.add_eq_zero.mp (by rw [add_comm] at h0; exact h0)
        calc t = v⁻¹ * (v * t) := by rw [← mul_assoc, inv_mul_cancel₀ hv, one_mul]
          _ = t₀ := by rw [hvt]
      rw [ite_eq_right_iff.mpr fun h ↦ (hnz h).elim, mul_zero]
    · intro hnot; exact False.elim (hnot (Finset.mem_univ t₀))

/-- **Desarguesian spread construction of normal bent partitions (lines 492–498)**: for all
`1 ≤ k ≤ m`, there exists a normal bent partition `{U, A₀, …, A_{2^k - 1}}` of `𝔽₂^{2m}`. -/
theorem exists_isNormalBentPartition_two_mul {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m) :
    ∃ (U : Set (Fin (2 * m) → ZMod 2)) (A : Fin (2 ^ k) → Set (Fin (2 * m) → ZMod 2)),
      IsNormalBentPartition U A := by
  classical
  let E := GaloisField 2 m
  let _ : Fintype E := Fintype.ofFinite E
  have hcardE : Fintype.card E = 2 ^ m := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 m (by omega)]
  have hm_finrank : Module.finrank (ZMod 2) E = m := by
    have hpow := card_eq_two_pow_finrank (E := E)
    rw [hcardE] at hpow
    exact (Nat.pow_right_injective (by norm_num : 1 < 2) hpow).symm
  let Φ : (Fin (2 * m) → ZMod 2) ≃ₗ[ZMod 2] E × E := traceDualPairEquiv hm_finrank
  have hcard_prod : Fintype.card E = Fintype.card (Fin (2 ^ k) × Fin (2 ^ (m - k))) := by
    rw [hcardE, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, ← pow_add,
      Nat.add_sub_of_le hkm]
  let ψ : E ≃ Fin (2 ^ k) × Fin (2 ^ (m - k)) := Fintype.equivOfCardEq hcard_prod
  let block : E → Fin (2 ^ k) := fun t ↦ (ψ t).1
  let U : Set (Fin (2 * m) → ZMod 2) := {x | (Φ x).1 = 0}
  let A : Fin (2 ^ k) → Set (Fin (2 * m) → ZMod 2) :=
    fun j ↦ {x | (Φ x).1 ≠ 0 ∧ block ((Φ x).2 * (Φ x).1⁻¹) = j}
  refine ⟨U, A, isNormalBentPartition_iff.mpr ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [Fintype.card_fin, show 2 ^ k = 2 * 2 ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk]]
    exact ⟨2 ^ (k - 1), by ring⟩
  · intro j₁ _ j₂ _ hne; change Disjoint (A j₁) (A j₂); rw [Set.disjoint_left]
    intro x hx₁ hx₂; exact hne (hx₁.2.symm.trans hx₂.2)
  · intro j; rw [Set.disjoint_left]; intro x hxU hxA; exact hxA.1 hxU
  · ext x
    simp only [U, A, Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_univ, iff_true]
    exact if hx0 : (Φ x).1 = 0 then Or.inl hx0 else Or.inr ⟨_, hx0, rfl⟩
  · exact ⟨0, by simp [U]⟩
  · intro j
    let t : E := ψ.symm (j, ⟨0, by positivity⟩)
    refine ⟨Φ.symm (1, t), ?_⟩
    simp only [A, Set.mem_ofPred_eq, LinearEquiv.apply_symm_apply, ne_eq, one_ne_zero,
      not_false_eq_true, inv_one, mul_one, true_and, block, t, Equiv.apply_symm_apply]
  · rintro f ⟨u₀, S, hS_card, hfU, hfS, hfSc⟩
    let g : E × E → ZMod 2 := f ∘ Φ.symm
    have hfg : f = g ∘ Φ := funext fun x ↦ by simp [g]
    rw [hfg, isMultivariateBent_comp_linearEquiv_iff_isBivariateBent Φ g]
    let c : E → ZMod 2 := fun t ↦ if block t ∈ S then 1 else 0
    refine isBivariateBent_spread u₀ c (fun y ↦ hfU (Φ.symm (0, y)) (by simp [U])) ?_ ?_
    · intro x hx t
      have hmem : Φ.symm (x, t * x) ∈ A (block t) := by
        simp only [A, Set.mem_ofPred_eq, LinearEquiv.apply_symm_apply, hx, ne_eq,
          not_false_eq_true, mul_assoc, mul_inv_cancel₀ hx, mul_one, true_and]
      by_cases hbt : block t ∈ S
      · simpa [c, hbt, g] using hfS (block t) hbt (Φ.symm (x, t * x)) hmem
      · simpa [c, hbt, g] using hfSc (block t) hbt (Φ.symm (x, t * x)) hmem
    · have hsum_ψ : (∑ t : E, (-1 : ℂ) ^ (c t).val) =
          ∑ p : Fin (2 ^ k) × Fin (2 ^ (m - k)), if p.1 ∈ S then (-1 : ℂ) else 1 :=
        Fintype.sum_equiv ψ _ _ fun t ↦ by
          by_cases hbt : block t ∈ S
          · simp [c, block, hbt, ZMod.val_one]
          · simp [c, block, hbt]
      have hprod : (∑ p : Fin (2 ^ k) × Fin (2 ^ (m - k)), if p.1 ∈ S then (-1 : ℂ) else 1) =
          (2 ^ (m - k) : ℂ) * ∑ j : Fin (2 ^ k), if j ∈ S then (-1 : ℂ) else 1 := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by by_cases hj : j ∈ S <;> simp [hj, nsmul_eq_mul]
      rw [hsum_ψ, hprod, ← Finset.sum_add_sum_compl S]
      have hS_sum : (∑ j ∈ S, if j ∈ S then (-1 : ℂ) else 1) = -(#S : ℂ) := by
        rw [Finset.sum_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ (h hj).elim,
          Finset.sum_const, nsmul_eq_mul]; ring
      have hSc_sum : (∑ j ∈ Sᶜ, if j ∈ S then (-1 : ℂ) else 1) = (#Sᶜ : ℂ) := by
        rw [Finset.sum_congr rfl fun j hj ↦ ite_eq_right_iff.mpr fun h ↦
          ((Finset.mem_compl.mp hj) h).elim, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard_eq : #Sᶜ = #S := by
        rw [Finset.card_compl]; rw [Fintype.card_fin] at hS_card ⊢; omega
      rw [hS_sum, hSc_sum, hcard_eq]; ring

/-- Existence of `ℤ_{2^k}`-bent functions on `𝔽₂^{2m}` for all `1 ≤ k ≤ m`. -/
theorem exists_isMvZ2kBent_two_mul {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) (hkm : k ≤ m) :
    ∃ f : (Fin (2 * m) → ZMod 2) → ZMod (2 ^ k), IsMvZ2kBent f := by
  classical
  obtain ⟨U, A, hpart⟩ := exists_isNormalBentPartition_two_mul hm hk hkm
  let f : (Fin (2 * m) → ZMod 2) → ZMod (2 ^ k) :=
    fun x ↦ if x ∈ U then 0 else
      if hj : ∃ j : Fin (2 ^ k), x ∈ A j then (hj.choose.val : ZMod (2 ^ k)) else 0
  refine ⟨f, hpart.isMvZ2kBent 0 (fun x hxU ↦ by simp [f, hxU]) fun j x hxj ↦ ?_⟩
  rcases isNormalBentPartition_iff.mp hpart with ⟨_, hdisj, hUdisj, _, _, _, _⟩
  have hxU : x ∉ U := fun hxU ↦ Set.disjoint_left.mp (hUdisj j) hxU hxj
  dsimp only [f]
  rw [ite_eq_right_iff.mpr fun h ↦ (hxU h).elim]
  split_ifs with h₂
  · have hchoose : h₂.choose = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hdisj (Set.mem_univ _) (Set.mem_univ j) hne) h₂.choose_spec hxj
    rw [hchoose]
  · exact absurd ⟨j, hxj⟩ h₂

/-- Non-vacuity witness for `IsMvZ2kBent` at `k = 2`, `n = 4`. -/
theorem exists_isMvZ2kBent_four_two :
    ∃ f : (Fin 4 → ZMod 2) → ZMod (2 ^ 2), IsMvZ2kBent f :=
  exists_isMvZ2kBent_two_mul (m := 2) (k := 2) (by decide) (by decide) (by decide)

end Papers.arxiv_2402_05677
