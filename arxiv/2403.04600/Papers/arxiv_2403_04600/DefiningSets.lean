module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Farzad Padashnick, Pedro
   M. Crespo, Markus Grassl, Javad Sharafi, "Equivalence of constacyclic codes with shift
   constants of different orders", arXiv:2403.04600 (v1), https://arxiv.org/abs/2403.04600, DOI:
   https://doi.org/10.1007/s10623-024-01512-9. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04600.Defs
public import PaperLib.InformationTheory.Coding.HermitianDual
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.SplittingField.Construction

import PaperLib.InformationTheory.Coding.BCHCode.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.FieldTheory.Separable
import TauCeti.FieldTheory.Finite.Four

/-!
# Defining-Set Constacyclic Codes, Coset Certification, and $\mathbb{F}_4$ Hermitian Duals

Formalization of the finite-field root, generator-polynomial, dimension, and Hermitian-duality
machinery underlying the examples in Sections 2 and 5 of Dastbasteh, Padashnick, Crespo, Grassl,
and Sharafi (`arXiv:2403.04600v1`):

1. **Fast cyclotomic coset certification**: `cyclotomicCosetMod_eq_toFinset_of_cycle` and
   `card_cyclotomicCosetMod_eq_of_cycle` reduce arbitrary `cyclotomicCosetMod q N s` computations to
   linear cycle verification on a `List ℕ`.
2. **Primitive `(orderOf a * n)`-th root remark** (Section 2, lines 203–211):
   `exists_isPrimitiveRoot_pow_eq_unit`, constructing a primitive `(orderOf a * n)`-th root of
   unity `α` in the splitting field of `X ^ (orderOf a * n) - 1` over `F` such that
   `α ^ n = algebraMap F _ (a : F)` whenever `Nat.Coprime n (Fintype.card F)`.
3. **Generator polynomial and exact dimension from defining sets**:
   `exists_genPoly_constacyclicCodeOfDefiningSet` and `finrank_constacyclicCodeOfDefiningSet`
   (`dim C = n - |A|`), plus intersection `constacyclicCodeOfDefiningSet_inf` and strict inclusion
   `constacyclicCodeOfDefiningSet_strictAnti`.
4. **$\mathbb{F}_4$ DFT and exact Hermitian dual of defining-set constacyclic codes**:
   `algebraMap_hermitianInner_eq_dft_sum`, `hermitianDual_constacyclicCodeOfDefiningSet`, and
   `hermitianDual_le_constacyclicCodeOfDefiningSet` for cyclic and `ω`-constacyclic codes of odd
   length `n` over `GaloisField 2 2`.

## Source correspondence

* `arXiv:2403.04600`
  `Equivalence_of_constacyclic_codes_with_shift_constants_of_different_orders.tex`:
  Section 2 (lines 195–235), Section 5 (Examples 5.1–5.6, lines 751–994).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_04600

open Finset Polynomial TauCeti CodingTheory Submodule

/-! ### 1. Fast `List ℕ`-certificate evaluation of `cyclotomicCosetMod` -/

section CosetCertification

/-- Every element of `cyclotomicCosetMod q N s` is strictly less than `N`. -/
theorem mem_cyclotomicCosetMod_lt {q N s x : ℕ} [NeZero N] (hx : x ∈ cyclotomicCosetMod q N s) :
    x < N :=
  ((mem_cyclotomicCosetMod).mp hx).1

/-- `cyclotomicCosetMod q N s` is closed under multiplication by `q` modulo `N`. -/
theorem natCast_mul_mem_cyclotomicCosetMod {q N s x : ℕ} [NeZero N]
    (hx : x ∈ cyclotomicCosetMod q N s) : (x * q) % N ∈ cyclotomicCosetMod q N s := by
  obtain ⟨_, k, hk⟩ := (mem_cyclotomicCosetMod).mp hx
  refine (mem_cyclotomicCosetMod).mpr ⟨Nat.mod_lt _ (NeZero.pos N), k + 1, ?_⟩
  have h1 : (x * q) % N ≡ x * q [MOD N] := Nat.mod_modEq _ N
  have h2 : x * q ≡ (s * q ^ k) * q [MOD N] := hk.mul_right q
  simpa [pow_succ, mul_assoc] using h1.trans h2

/-- Certify `cyclotomicCosetMod q N s = L.toFinset` from a nonempty list `L` of residues `< N`
forming a closed `(· * q) % N` cycle starting at `s % N`. -/
theorem cyclotomicCosetMod_eq_toFinset_of_cycle {q N s : ℕ} [NeZero N] (L : List ℕ)
    (hlt : L.all (fun x ↦ decide (x < N)) = true)
    (hhead : L.head? = some (s % N))
    (hstep : (L.zip (L.drop 1 ++ [s % N])).all (fun p ↦ decide (p.1 * q % N = p.2)) = true) :
    cyclotomicCosetMod q N s = L.toFinset := by
  have hne : L ≠ [] := fun h ↦ by simp [h] at hhead
  have hlen_pos : 0 < L.length := List.length_pos_of_ne_nil hne
  have h0 : L[0]'hlen_pos = s % N := by
    cases L with
    | nil => exact (hne rfl).elim
    | cons a t => simpa using hhead
  have hlt_mem : ∀ x ∈ L, x < N := fun x hx ↦
    of_decide_eq_true (List.all_eq_true.mp hlt x hx)
  have hlen_eq : (L.drop 1 ++ [s % N]).length = L.length := by
    simp only [List.length_append, List.length_drop, List.length_singleton]; omega
  have hzip_step : ∀ i (hi : i < L.length),
      L[i] * q % N = (L.drop 1 ++ [s % N])[i]'(hlen_eq ▸ hi) := fun i hi ↦ by
    have hi_zip : i < (L.zip (L.drop 1 ++ [s % N])).length := by
      rw [List.length_zip, hlen_eq, min_self]; exact hi
    have hmem : (L[i], (L.drop 1 ++ [s % N])[i]'(hlen_eq ▸ hi)) ∈
        L.zip (L.drop 1 ++ [s % N]) := by
      rw [← List.getElem_zip]; exact List.getElem_mem hi_zip
    exact of_decide_eq_true (List.all_eq_true.mp hstep _ hmem)
  have hidx_pow : ∀ i (hi : i < L.length), L[i] = (s * q ^ i) % N := by
    intro i; induction i with
    | zero => intro _; simpa using h0
    | succ i ih =>
      intro hi
      have hi0 : i < L.length := Nat.lt_of_succ_lt hi
      have hst := hzip_step i hi0
      have hrhs : (L.drop 1 ++ [s % N])[i]'(hlen_eq ▸ hi0) = L[i + 1] := by
        have hdrop : i < (L.drop 1).length := by rw [List.length_drop]; omega
        rw [List.getElem_append_left hdrop, List.getElem_drop]
        congr 1; omega
      rw [hrhs, ih hi0] at hst
      calc
        L[i + 1] = ((s * q ^ i) % N * q) % N := hst.symm
        _ = (s * q ^ (i + 1)) % N := by rw [Nat.mod_mul_mod, pow_succ, mul_assoc]
  have hpow_mem : ∀ k : ℕ, ∃ i : ℕ, ∃ (hi : i < L.length), (s * q ^ k) % N = L[i] := by
    intro k; induction k with
    | zero => exact ⟨0, hlen_pos, by simpa using h0.symm⟩
    | succ k ih =>
      obtain ⟨i, hi, hik⟩ := ih
      have hst := hzip_step i hi
      by_cases hi1 : i + 1 < L.length
      · have hrhs : (L.drop 1 ++ [s % N])[i]'(hlen_eq ▸ hi) = L[i + 1] := by
          have hdrop : i < (L.drop 1).length := by rw [List.length_drop]; omega
          rw [List.getElem_append_left hdrop, List.getElem_drop]
          congr 1; omega
        refine ⟨i + 1, hi1, ?_⟩
        rw [← hrhs, ← hst, ← hik, pow_succ, ← mul_assoc, Nat.mod_mul_mod]
      · have hge : (L.drop 1).length ≤ i := by rw [List.length_drop]; omega
        have hrhs : (L.drop 1 ++ [s % N])[i]'(hlen_eq ▸ hi) = s % N := by
          rw [List.getElem_append_right hge]; simp
        refine ⟨0, hlen_pos, ?_⟩
        rw [h0, ← hrhs, ← hst, ← hik, pow_succ, ← mul_assoc, Nat.mod_mul_mod]
  ext x
  rw [mem_cyclotomicCosetMod, List.mem_toFinset]
  constructor
  · rintro ⟨hxN, k, hk⟩
    obtain ⟨i, hi, hik⟩ := hpow_mem k
    have hxm : x = (s * q ^ k) % N := (Nat.mod_eq_of_lt hxN).symm.trans hk
    rw [hxm, hik]
    exact List.getElem_mem hi
  · intro hxL
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hxL
    refine ⟨hlt_mem _ (List.getElem_mem hi), i, ?_⟩
    rw [hidx_pow i hi]; exact Nat.mod_modEq _ N

/-- Certify the cardinality of `cyclotomicCosetMod q N s` from a duplicate-free cycle `L`. -/
theorem card_cyclotomicCosetMod_eq_of_cycle {q N s : ℕ} [NeZero N] (L : List ℕ)
    (hnodup : L.Nodup) (hlt : L.all (fun x ↦ decide (x < N)) = true)
    (hhead : L.head? = some (s % N))
    (hstep : (L.zip (L.drop 1 ++ [s % N])).all (fun p ↦ decide (p.1 * q % N = p.2)) = true) :
    (cyclotomicCosetMod q N s).card = L.length := by
  rw [cyclotomicCosetMod_eq_toFinset_of_cycle L hlt hhead hstep, List.toFinset_card_of_nodup hnodup]

end CosetCertification

/-! ### 2. Splitting-field primitive `(orderOf a * n)`-th root (Remark, lines 203–211) -/

section PrimitiveRootSplitting

/-- Over a finite field `F`, for any positive length `n` with `Nat.Coprime n (Fintype.card F)` and
any shift constant `a : Fˣ` of order `t = orderOf a`, the splitting field of `X ^ (t * n) - 1`
contains a primitive `(t * n)`-th root of unity `α` satisfying `α ^ n = algebraMap F _ (a : F)`. -/
theorem exists_isPrimitiveRoot_pow_eq_unit (F : Type*) [Field F] [Fintype F] {n : ℕ} [NeZero n]
    (hcop : Nat.Coprime n (Fintype.card F)) (a : Fˣ) :
    ∃ α : (X ^ (orderOf a * n) - 1 : F[X]).SplittingField,
      IsPrimitiveRoot α (orderOf a * n) ∧ α ^ n = algebraMap F _ (a : F) := by
  classical
  set t := orderOf a
  have ht_pos : 0 < t := orderOf_pos a
  have : NeZero t := ⟨ht_pos.ne'⟩
  have hN_pos : 0 < t * n := Nat.mul_pos ht_pos (NeZero.pos n)
  have : NeZero (t * n) := ⟨hN_pos.ne'⟩
  have ha_pow : a ^ (Fintype.card F - 1) = 1 := Units.ext <| by
    simpa using FiniteField.pow_card_sub_one_eq_one (a : F) a.ne_zero
  have ht_dvd : t ∣ Fintype.card F - 1 := orderOf_dvd_iff_pow_eq_one.mpr ha_pow
  have hcop_card_sub : Nat.Coprime (Fintype.card F - 1) (Fintype.card F) := by
    have h1 : 1 ≤ Fintype.card F := Fintype.card_pos
    simpa [Nat.sub_add_cancel h1] using
      Nat.coprime_self_add_right.mpr (Nat.coprime_one_right (Fintype.card F - 1))
  have hcop_t : Nat.Coprime t (Fintype.card F) := hcop_card_sub.coprime_dvd_left ht_dvd
  have hcop_N : Nat.Coprime (t * n) (Fintype.card F) := hcop_t.mul_left hcop
  obtain ⟨p, hcharF, d, hp, hcard⟩ := FiniteField.card' F
  have : Fact p.Prime := ⟨hp⟩
  have hndvd : ¬ p ∣ t * n := fun hpn ↦ hp.not_dvd_one <| by
    have hdvd_card : p ∣ Fintype.card F := hcard ▸ dvd_pow_self p d.pos.ne'
    exact hcop_N ▸ Nat.dvd_gcd hpn hdvd_card
  have hNF : ((t * n : ℕ) : F) ≠ 0 := mt (CharP.cast_eq_zero_iff F p (t * n)).mp hndvd
  let K := (X ^ (t * n) - 1 : F[X]).SplittingField
  have hNK : ((t * n : ℕ) : K) ≠ 0 := by
    rw [← map_natCast (algebraMap F K)]; exact (_root_.map_ne_zero (algebraMap F K)).mpr hNF
  have hsplitK : (X ^ (t * n) - 1 : K[X]).Splits := by
    rw [show (X ^ (t * n) - 1 : K[X]) = (X ^ (t * n) - 1 : F[X]).map (algebraMap F K) by simp]
    exact SplittingField.splits _
  have hnodup : (nthRoots (t * n) (1 : K)).Nodup := by
    simpa only [nthRoots, map_one] using
      Polynomial.nodup_roots (X_pow_sub_one_separable_iff.mpr hNK)
  have hdegK : (X ^ (t * n) - (1 : K[X])).natDegree = t * n := by
    have h1 : (X ^ (t * n) - C (1 : K)).natDegree = t * n := natDegree_X_pow_sub_C (1 : K)
    simpa only [C_1] using h1
  have hcard_roots : (nthRoots (t * n) (1 : K)).card = t * n := by
    rw [nthRoots, map_one, ← hsplitK.natDegree_eq_card_roots, hdegK]
  let e : {x : K // x ∈ nthRoots (t * n) (1 : K)} ≃ (nthRoots (t * n) (1 : K)).toFinset :=
    ⟨fun x ↦ ⟨x.1, Multiset.mem_toFinset.mpr x.2⟩,
      fun x ↦ ⟨x.1, Multiset.mem_toFinset.mp x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  obtain ⟨ζ₀, hζ₀⟩ := card_rootsOfUnity_eq_iff_exists_isPrimitiveRoot.mp <| by
    rw [Nat.card_congr ((rootsOfUnityEquivNthRoots K (t * n)).trans e),
      Nat.card_eq_fintype_card, Fintype.card_coe, Multiset.toFinset_card_of_nodup hnodup,
      hcard_roots]
  have hζ₁ : IsPrimitiveRoot (ζ₀ ^ n) t := by
    simpa [Nat.mul_div_cancel _ (NeZero.pos n)] using
      hζ₀.pow_of_dvd (NeZero.ne n) ⟨t, mul_comm _ _⟩
  have haK_pow : (algebraMap F K (a : F)) ^ t = 1 := by
    rw [← map_pow, show (a : F) ^ t = ((a ^ t : Fˣ) : F) from rfl, pow_orderOf_eq_one,
      Units.val_one, map_one]
  obtain ⟨i, _, hi⟩ := hζ₁.eq_pow_of_pow_eq_one haK_pow
  have hi_cop : Nat.Coprime i t := by
    rw [Nat.coprime_iff_gcd_eq_one]
    set g := Nat.gcd i t
    have hgt : g ∣ t := Nat.gcd_dvd_right i t
    have hgi : g ∣ i := Nat.gcd_dvd_left i t
    have hexp : i * (t / g) = (i / g) * t := by
      calc
        i * (t / g) = (i * t) / g := (Nat.mul_div_assoc i hgt).symm
        _ = (t * i) / g := by rw [mul_comm]
        _ = t * (i / g) := Nat.mul_div_assoc t hgi
        _ = (i / g) * t := mul_comm _ _
    have ha_div : a ^ (t / g) = 1 := Units.ext <| (algebraMap F K).injective <| by
      rw [Units.val_one, map_one, show ((a ^ (t / g) : Fˣ) : F) = (a : F) ^ (t / g) from rfl,
        map_pow, ← hi, ← pow_mul, hexp, mul_comm (i / g) t, pow_mul, hζ₁.pow_eq_one, one_pow]
    have htdvd : t ∣ t / g := orderOf_dvd_iff_pow_eq_one.mpr ha_div
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right i ht_pos
    have hle : t ≤ t / g := Nat.le_of_dvd (Nat.div_pos (Nat.le_of_dvd ht_pos hgt) hg_pos) htdvd
    by_contra hne1
    have hg2 : 2 ≤ g := by omega
    have hlt' : t / g < t := Nat.div_lt_self ht_pos hg2
    omega
  let M : ℕ := ∏ q ∈ n.primeFactors.filter (fun q ↦ ¬ q ∣ t), q
  have hMt_cop : Nat.Coprime t M := Nat.Coprime.prod_right fun q hq ↦
    ((Nat.Prime.coprime_iff_not_dvd (Nat.prime_of_mem_primeFactors
      (Finset.mem_filter.mp hq).1)).mpr (Finset.mem_filter.mp hq).2).symm
  obtain ⟨j, hjt, hjM⟩ := Nat.chineseRemainder hMt_cop i 1
  have hj_cop_t : Nat.Coprime j t := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec t j, hjt, ← Nat.gcd_rec t i,
      Nat.gcd_comm, hi_cop.gcd_eq_one]
  have hj_cop_n : Nat.Coprime j n := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hg1
    obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd hg1
    have hqj : q ∣ j := hqd.trans (Nat.gcd_dvd_left j n)
    have hqn : q ∣ n := hqd.trans (Nat.gcd_dvd_right j n)
    by_cases hqt : q ∣ t
    · exact hq.not_dvd_one (hj_cop_t.gcd_eq_one ▸ Nat.dvd_gcd hqj hqt)
    · have hqM : q ∣ M := Finset.dvd_prod_of_mem _
        (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hqn, NeZero.ne n⟩, hqt⟩)
      have hj_cop_M : Nat.Coprime j M := by
        rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec M j, hjM, ← Nat.gcd_rec M 1,
          Nat.gcd_one_right]
      exact hq.not_dvd_one (hj_cop_M.gcd_eq_one ▸ Nat.dvd_gcd hqj hqM)
  have hζ₁_mod : ∀ k : ℕ, (ζ₀ ^ n) ^ k = (ζ₀ ^ n) ^ (k % t) := fun k ↦ by
    calc (ζ₀ ^ n) ^ k
        = (ζ₀ ^ n) ^ (t * (k / t) + k % t) := by rw [Nat.div_add_mod]
      _ = ((ζ₀ ^ n) ^ t) ^ (k / t) * (ζ₀ ^ n) ^ (k % t) := by
          rw [pow_add]; congr 1; exact pow_mul (ζ₀ ^ n) t (k / t)
      _ = (ζ₀ ^ n) ^ (k % t) := by rw [hζ₁.pow_eq_one, one_pow, one_mul]
  refine ⟨ζ₀ ^ j, hζ₀.pow_of_coprime j (hj_cop_t.mul_right hj_cop_n), ?_⟩
  change (ζ₀ ^ j) ^ n = algebraMap F K (a : F)
  rw [← pow_mul, mul_comm j n, pow_mul, hζ₁_mod j, hjt, ← hζ₁_mod i, hi]

/-- Whenever `α ^ n = algebraMap F K (a : F)` and `s % orderOf a = 1 % orderOf a`,
`(α ^ s) ^ n = algebraMap F K (a : F)`. -/
theorem pow_n_eq_of_mod_orderOf {F K : Type*} [Field F] [Field K] [Algebra F K] {n : ℕ}
    {a : Fˣ} {α : K} (hαn : α ^ n = algebraMap F K (a : F)) {s : ℕ}
    (hs : s % orderOf a = 1 % orderOf a) :
    (α ^ s) ^ n = algebraMap F K (a : F) := by
  have ha_mod : ∀ k : ℕ, a ^ k = a ^ (k % orderOf a) := fun k ↦ by
    conv_lhs => rw [← Nat.div_add_mod k (orderOf a), pow_add, pow_mul, pow_orderOf_eq_one,
      one_pow, one_mul]
  have has : a ^ s = a := by rw [ha_mod s, hs, ← ha_mod 1, pow_one]
  rw [← pow_mul, mul_comm s n, pow_mul, hαn, ← map_pow,
    show (a : F) ^ s = ((a ^ s : Fˣ) : F) from rfl, has]

end PrimitiveRootSplitting

/-! ### 3. Generator polynomials, intersections, and exact dimension from defining sets -/

section DefiningSetAlgebra

/-- Intersection of two defining-set constacyclic codes corresponds to the union of defining sets.
-/
theorem constacyclicCodeOfDefiningSet_inf {F K : Type*} [Field F] [Field K] [Algebra F K]
    (n : ℕ) (α : K) (A B : Finset ℕ) :
    constacyclicCodeOfDefiningSet (F := F) n α A ⊓ constacyclicCodeOfDefiningSet n α B =
      constacyclicCodeOfDefiningSet n α (A ∪ B) := by
  ext v
  simp only [Submodule.mem_inf, mem_constacyclicCodeOfDefiningSet, Finset.mem_union]
  exact ⟨fun ⟨hA, hB⟩ s hs ↦ hs.elim (hA s) (hB s),
    fun hAB ↦ ⟨fun s hs ↦ hAB s (Or.inl hs), fun s hs ↦ hAB s (Or.inr hs)⟩⟩


/-- For a finite field `F` of order `q`, extension `K/F`, primitive `N`-th root `α : K`, and any
`q`-closed defining set `A ⊆ Finset.range N` whose roots `(α ^ s) ^ n` equal `(a : F)`:
1. `constacyclicCodeOfDefiningSet n α A = cyclicCodeOfGenPoly n g` for a monic divisor
   `g ∣ X ^ n - C (a : F)` of degree `A.card`;
2. `Module.finrank F (constacyclicCodeOfDefiningSet n α A) = n - A.card`. -/
theorem exists_genPoly_constacyclicCodeOfDefiningSet {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] {n N : ℕ} [NeZero N] {a : Fˣ} {α : K}
    (hα : IsPrimitiveRoot α N) {A : Finset ℕ}
    (hlt : ∀ s ∈ A, s < N)
    (hclosed : ∀ s ∈ A, (s * Fintype.card F) % N ∈ A)
    (hroot : ∀ s ∈ A, (α ^ s) ^ n = algebraMap F K (a : F)) :
    ∃ g : F[X],
      g.Monic ∧
      g ∣ X ^ n - Polynomial.C (a : F) ∧
      g.natDegree = A.card ∧
      (∀ s ∈ A, Polynomial.aeval (α ^ s) g = 0) ∧
      constacyclicCodeOfDefiningSet (F := F) n α A = cyclicCodeOfGenPoly n g := by
  classical
  set q := Fintype.card F
  have hcop : q.Coprime N := by
    simpa [q, Nat.card_eq_fintype_card] using
      Coding.coprime_natCard_of_isPrimitiveRoot (F := F) hα
  let Amod : Finset (ZMod N) := A.image (Nat.cast : ℕ → ZMod N)
  have hAmod_card : Amod.card = A.card := Finset.card_image_of_injOn fun x hx y hy hxy ↦ by
    have hx' := ZMod.val_natCast_of_lt (hlt x hx)
    have hy' := ZMod.val_natCast_of_lt (hlt y hy)
    rw [← hx', ← hy', hxy]
  have hAmod_val : ∀ γ ∈ Amod, γ.val ∈ A := by
    intro γ hγ
    rcases Finset.mem_image.mp hγ with ⟨s, hs, rfl⟩
    rwa [ZMod.val_natCast_of_lt (hlt s hs)]
  have hAmod_coset : ∀ γ ∈ Amod, ZMod.cyclotomicCoset N q γ ⊆ Amod := by
    intro γ hγ x hx
    rcases Finset.mem_image.mp hγ with ⟨s, hs, rfl⟩
    obtain ⟨k, rfl⟩ := ZMod.mem_cyclotomicCoset.mp hx
    have hmem : (s * q ^ k) % N ∈ A := by
      clear hx
      induction k with
      | zero => simpa [Nat.mod_eq_of_lt (hlt s hs)] using hs
      | succ k ih =>
        have hst := hclosed _ ih
        simpa [Nat.mod_mul_mod, pow_succ, mul_assoc] using hst
    refine Finset.mem_image.mpr ⟨(s * q ^ k) % N, hmem, ?_⟩
    rw [ZMod.natCast_mod]; push_cast; rfl
  let L : Finset (ZMod N) := Amod.image (ZMod.cosetLeader N q)
  have hL_sub : L ⊆ Amod := by
    intro δ hδ
    rcases Finset.mem_image.mp hδ with ⟨γ, hγ, rfl⟩
    exact hAmod_coset γ hγ (ZMod.cosetLeader_mem_cyclotomicCoset N q γ)
  have hAmod_bi : Amod = L.biUnion (ZMod.cyclotomicCoset N q) := by
    refine le_antisymm (fun γ hγ ↦ Finset.mem_biUnion.mpr
        ⟨ZMod.cosetLeader N q γ, Finset.mem_image_of_mem _ hγ, ?_⟩)
      (Finset.biUnion_subset.mpr fun δ hδ ↦ hAmod_coset δ (hL_sub hδ))
    rw [ZMod.cyclotomicCoset_eq_of_mem hcop (ZMod.cosetLeader_mem_cyclotomicCoset N q γ)]
    exact ZMod.self_mem_cyclotomicCoset N q γ
  have hL_disj : (L : Set (ZMod N)).PairwiseDisjoint (ZMod.cyclotomicCoset N q) := by
    intro γ₁ hγ₁ γ₂ hγ₂ hne
    rcases Finset.mem_image.mp hγ₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hγ₂ with ⟨x₂, _, rfl⟩
    rcases ZMod.cyclotomicCoset_eq_or_disjoint hcop
        (ZMod.cosetLeader N q x₁) (ZMod.cosetLeader N q x₂) with heq | hdisj
    · refine absurd ?_ hne
      have hmem : ZMod.cosetLeader N q x₁ ∈
          ZMod.cyclotomicCoset N q (ZMod.cosetLeader N q x₂) :=
        heq ▸ ZMod.self_mem_cyclotomicCoset N q _
      have heq' := ZMod.cosetLeader_eq_of_mem hcop hmem
      rwa [ZMod.cosetLeader_cosetLeader hcop, ZMod.cosetLeader_cosetLeader hcop] at heq'
    · exact hdisj
  let g : F[X] := ∏ γ ∈ L, minpoly F (α ^ γ.val)
  have hint : ∀ γ : ZMod N, IsIntegral F (α ^ γ.val) := fun γ ↦
    ⟨X ^ N - 1, monic_X_pow_sub_C 1 (NeZero.ne N), by
      rw [eval₂_sub, eval₂_X_pow, eval₂_one, ← pow_mul, mul_comm γ.val N, pow_mul,
        hα.pow_eq_one, one_pow, sub_self]⟩
  have hg_mon : g.Monic := monic_prod_of_monic _ _ fun γ _ ↦ minpoly.monic (hint γ)
  have hg_map : g.map (algebraMap F K) = ∏ γ ∈ Amod, (X - C (α ^ γ.val)) := by
    rw [Polynomial.map_prod]
    simp_rw [ZMod.map_minpoly_pow_val_eq_prod_of_isPrimitiveRoot F hα]
    rw [hAmod_bi, Finset.prod_biUnion hL_disj]
  have hg_pair : (L : Set (ZMod N)).Pairwise fun γ₁ γ₂ ↦
      IsRelPrime (minpoly F (α ^ γ₁.val)) (minpoly F (α ^ γ₂.val)) := by
    intro γ₁ hγ₁ γ₂ hγ₂ hne
    have hirr₁ := ZMod.irreducible_minpoly_pow_val_of_isPrimitiveRoot F hα γ₁
    have hirr₂ := ZMod.irreducible_minpoly_pow_val_of_isPrimitiveRoot F hα γ₂
    refine hirr₁.isRelPrime_iff_not_dvd.mpr fun hdvd ↦ hne ?_
    have heq := eq_of_monic_of_associated (minpoly.monic (hint γ₁)) (minpoly.monic (hint γ₂))
      (hirr₁.associated_of_dvd hirr₂ hdvd)
    have hmem := (ZMod.minpoly_pow_val_eq_iff_of_isPrimitiveRoot F hα).mp heq
    rcases Finset.mem_image.mp hγ₁ with ⟨x₁, _, rfl⟩
    rcases Finset.mem_image.mp hγ₂ with ⟨x₂, _, rfl⟩
    have heq' := ZMod.cosetLeader_eq_of_mem hcop hmem
    rwa [ZMod.cosetLeader_cosetLeader hcop, ZMod.cosetLeader_cosetLeader hcop] at heq'
  have hg_dvd : g ∣ X ^ n - Polynomial.C (a : F) :=
    Finset.prod_dvd_of_isRelPrime hg_pair fun γ hγ ↦ minpoly.dvd F (α ^ γ.val) <| by
      rw [map_sub, map_pow, aeval_X, aeval_C, hroot _ (hAmod_val γ (hL_sub hγ)), sub_self]
  have hg_deg : g.natDegree = A.card := by
    rw [← Polynomial.natDegree_map_eq_of_injective (algebraMap F K).injective, hg_map,
      Polynomial.natDegree_prod_of_monic _ _ (fun _ _ ↦ monic_X_sub_C _)]
    simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, smul_eq_mul, mul_one,
      hAmod_card]
  have hpow_inj : Function.Injective (fun γ : ZMod N ↦ α ^ γ.val) := fun γ₁ γ₂ heq ↦
    ZMod.val_injective N (hα.pow_inj (ZMod.val_lt γ₁) (ZMod.val_lt γ₂) heq)
  have hg_eval : ∀ s ∈ A, Polynomial.aeval (α ^ s) g = 0 := fun s hs ↦ by
    have hγ : (s : ZMod N) ∈ Amod := Finset.mem_image_of_mem _ hs
    have hval : ((s : ZMod N)).val = s := ZMod.val_natCast_of_lt (hlt s hs)
    rw [← hval, Polynomial.aeval_def, ← Polynomial.eval_map, hg_map, Polynomial.eval_prod,
      Finset.prod_eq_zero_iff]
    exact ⟨(s : ZMod N), hγ, by simp⟩
  have hcode_eq : constacyclicCodeOfDefiningSet (F := F) n α A = cyclicCodeOfGenPoly n g := by
    ext v
    rw [mem_constacyclicCodeOfDefiningSet, mem_cyclicCodeOfGenPoly,
      ← Polynomial.map_dvd_map (algebraMap F K) (algebraMap F K).injective hg_mon, hg_map]
    constructor
    · intro hv
      refine Finset.prod_dvd_of_coprime (fun γ₁ _ γ₂ _ hne ↦
        Polynomial.isCoprime_X_sub_C_of_isUnit_sub (isUnit_iff_ne_zero.mpr
          (sub_ne_zero.mpr (hpow_inj.ne hne)))) fun γ hγ ↦ ?_
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_map, ← aeval_def]
      exact hv _ (hAmod_val γ hγ)
    · intro hdvd s hs
      have hγ : (s : ZMod N) ∈ Amod := Finset.mem_image_of_mem _ hs
      have hd₁ : (X - C (α ^ (s : ZMod N).val)) ∣ (codewordToPoly v).map (algebraMap F K) :=
        (Finset.dvd_prod_of_mem _ hγ).trans hdvd
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot.def, Polynomial.eval_map, ← aeval_def,
        ZMod.val_natCast_of_lt (hlt s hs)] at hd₁
      exact hd₁
  exact ⟨g, hg_mon, hg_dvd, hg_deg, hg_eval, hcode_eq⟩

/-- Under the hypotheses of `exists_genPoly_constacyclicCodeOfDefiningSet`, the dimension of
`constacyclicCodeOfDefiningSet n α A` equals `n - A.card`. -/
theorem finrank_constacyclicCodeOfDefiningSet {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] {n N : ℕ} [NeZero n] [NeZero N] {a : Fˣ} {α : K}
    (hα : IsPrimitiveRoot α N) {A : Finset ℕ}
    (hlt : ∀ s ∈ A, s < N)
    (hclosed : ∀ s ∈ A, (s * Fintype.card F) % N ∈ A)
    (hroot : ∀ s ∈ A, (α ^ s) ^ n = algebraMap F K (a : F)) :
    Module.finrank F (constacyclicCodeOfDefiningSet (F := F) n α A) = n - A.card := by
  obtain ⟨g, _, hg_dvd, hg_deg, _, hcode_eq⟩ :=
    exists_genPoly_constacyclicCodeOfDefiningSet hα hlt hclosed hroot
  rw [hcode_eq, finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hg_dvd, hg_deg]

/-- Strict containment of defining sets (`A ⊂ B`, `B.card ≤ n`) yields strict containment
`constacyclicCodeOfDefiningSet n α B < constacyclicCodeOfDefiningSet n α A`. -/
theorem constacyclicCodeOfDefiningSet_strictAnti {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] {n N : ℕ} [NeZero n] [NeZero N] {a : Fˣ} {α : K}
    (hα : IsPrimitiveRoot α N) {A B : Finset ℕ} (hAB : A ⊂ B) (hBn : B.card ≤ n)
    (hltA : ∀ s ∈ A, s < N) (hltB : ∀ s ∈ B, s < N)
    (hclosedA : ∀ s ∈ A, (s * Fintype.card F) % N ∈ A)
    (hclosedB : ∀ s ∈ B, (s * Fintype.card F) % N ∈ B)
    (hrootA : ∀ s ∈ A, (α ^ s) ^ n = algebraMap F K (a : F))
    (hrootB : ∀ s ∈ B, (α ^ s) ^ n = algebraMap F K (a : F)) :
    constacyclicCodeOfDefiningSet (F := F) n α B <
      constacyclicCodeOfDefiningSet n α A := by
  refine lt_of_le_of_ne (constacyclicCodeOfDefiningSet_antitone n α hAB.1) fun heq ↦ ?_
  have hdim_eq := congrArg (fun C : LinearCode F (Fin n) ↦ Module.finrank F C) heq
  rw [finrank_constacyclicCodeOfDefiningSet hα hltB hclosedB hrootB,
    finrank_constacyclicCodeOfDefiningSet hα hltA hclosedA hrootA] at hdim_eq
  have hcard_lt : A.card < B.card := Finset.card_lt_card hAB
  omega

end DefiningSetAlgebra

/-! ### 4. $\mathbb{F}_4$ DFT and exact Hermitian dual of defining-set constacyclic codes -/

section F4HermitianDualDFT

/-- Canonical root exponent set modulo `t * n`: `{(k * t + 1) % (t * n) | 0 ≤ k < n}`. -/
def constacyclicRootSetMod (t n : ℕ) : Finset ℕ :=
  (Finset.range n).image (fun k ↦ (k * t + 1) % (t * n))

/-- Definitional unfolding of `constacyclicRootSetMod`. -/
theorem constacyclicRootSetMod_def (t n : ℕ) :
    constacyclicRootSetMod t n = (Finset.range n).image (fun k ↦ (k * t + 1) % (t * n)) := by
  rfl

private lemma rootSetMod_injOn {t n : ℕ} (ht : 0 < t) :
    Set.InjOn (fun k ↦ (k * t + 1) % (t * n)) (Finset.range n) := by
  intro k₁ hk₁ k₂ hk₂ heq
  dsimp only at heq
  rw [Finset.coe_range, Set.mem_Iio] at hk₁ hk₂
  have hlt₁ : k₁ * t < t * n := by
    have : (k₁ + 1) * t ≤ n * t := Nat.mul_le_mul_right t hk₁
    rw [add_mul, one_mul] at this; rw [mul_comm t n]; omega
  have hlt₂ : k₂ * t < t * n := by
    have : (k₂ + 1) * t ≤ n * t := Nat.mul_le_mul_right t hk₂
    rw [add_mul, one_mul] at this; rw [mul_comm t n]; omega
  by_cases hn1 : t = 1 ∧ k₁ = n - 1
  · rcases hn1 with ⟨rfl, rfl⟩
    by_cases hk₂_end : k₂ = n - 1
    · exact hk₂_end.symm
    · have h1 : (n - 1) * 1 + 1 = 1 * n := by omega
      have h2 : k₂ * 1 + 1 < 1 * n := by omega
      rw [h1, Nat.mod_self, Nat.mod_eq_of_lt h2] at heq; omega
  · have hlt₁' : k₁ * t + 1 < t * n := by
      have hle : k₁ * t + t ≤ n * t := by
        simpa [add_mul, one_mul] using Nat.mul_le_mul_right t hk₁
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt ht) with ht1 | ht1
      · have hk₁_ne : k₁ ≠ n - 1 := fun h ↦ hn1 ⟨ht1.symm, h⟩
        rw [← ht1] at hle ⊢; omega
      · rw [mul_comm t n]; omega
    by_cases hn2 : t = 1 ∧ k₂ = n - 1
    · rcases hn2 with ⟨rfl, rfl⟩
      have h2 : (n - 1) * 1 + 1 = 1 * n := by omega
      rw [Nat.mod_eq_of_lt hlt₁', h2, Nat.mod_self] at heq; omega
    · have hlt₂' : k₂ * t + 1 < t * n := by
        have hle : k₂ * t + t ≤ n * t := by
          simpa [add_mul, one_mul] using Nat.mul_le_mul_right t hk₂
        rcases eq_or_lt_of_le (Nat.succ_le_of_lt ht) with ht1 | ht1
        · have hk₂_ne : k₂ ≠ n - 1 := fun h ↦ hn2 ⟨ht1.symm, h⟩
          rw [← ht1] at hle ⊢; omega
        · rw [mul_comm t n]; omega
      rw [Nat.mod_eq_of_lt hlt₁', Nat.mod_eq_of_lt hlt₂'] at heq
      exact Nat.eq_of_mul_eq_mul_right ht (Nat.add_right_cancel heq)

/-- Every element of `constacyclicRootSetMod t n` is `< t * n` and congruent to `1` modulo `t`. -/
theorem mem_constacyclicRootSetMod {t n s : ℕ} (ht : 0 < t) (hn : 0 < n) :
    s ∈ constacyclicRootSetMod t n ↔ s < t * n ∧ s % t = 1 % t := by
  rw [constacyclicRootSetMod_def, Finset.mem_image]
  constructor
  · rintro ⟨k, hk, rfl⟩
    refine ⟨Nat.mod_lt _ (Nat.mul_pos ht hn), ?_⟩
    have hdvd : t ∣ t * n := dvd_mul_right t n
    rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod, Nat.mul_mod_left, zero_add, Nat.mod_mod]
  · rintro ⟨hsN, hst⟩
    by_cases ht1 : t = 1
    · subst ht1
      rw [one_mul] at hsN
      rcases Nat.eq_zero_or_pos s with rfl | hs_pos
      · exact ⟨n - 1, Finset.mem_range.mpr (Nat.sub_lt hn Nat.one_pos), by
          rw [mul_one, one_mul, Nat.sub_add_cancel hn, Nat.mod_self]⟩
      · exact ⟨s - 1, Finset.mem_range.mpr (by omega), by
          rw [mul_one, one_mul, Nat.sub_add_cancel hs_pos, Nat.mod_eq_of_lt hsN]⟩
    · have hmod : s % t = 1 := hst.trans (Nat.mod_eq_of_lt (by omega))
      have hk : s / t < n := by
        have hlt' : (s / t) * t < n * t := by
          have hdiv := Nat.div_add_mod s t
          rw [mul_comm t (s / t)] at hdiv
          rw [mul_comm t n] at hsN
          omega
        exact Nat.lt_of_mul_lt_mul_right hlt'
      refine ⟨s / t, Finset.mem_range.mpr hk, ?_⟩
      rw [mul_comm (s / t) t, ← hmod, Nat.div_add_mod s t]
      exact Nat.mod_eq_of_lt hsN

/-- When `0 < t` and `0 < n`, `constacyclicRootSetMod t n` has cardinality `n`. -/
theorem card_constacyclicRootSetMod {t n : ℕ} (ht : 0 < t) :
    (constacyclicRootSetMod t n).card = n := by
  rw [constacyclicRootSetMod_def, Finset.card_image_of_injOn (rootSetMod_injOn ht),
    Finset.card_range]

/-- Hermitian dual defining-set filter over `Ω`: residues `s ∈ Ω` such that
`s + 2 * a₀ ≢ 0 [MOD N]` for all `a₀ ∈ A`. -/
def constacyclicHermitianDualSet (N : ℕ) (Ω A : Finset ℕ) : Finset ℕ :=
  Ω.filter fun s ↦ ∀ a₀ ∈ A, (s + 2 * a₀) % N ≠ 0

/-- Definitional unfolding of `constacyclicHermitianDualSet`. -/
theorem constacyclicHermitianDualSet_def (N : ℕ) (Ω A : Finset ℕ) :
    constacyclicHermitianDualSet N Ω A =
      Ω.filter fun s ↦ ∀ a₀ ∈ A, (s + 2 * a₀) % N ≠ 0 := by rfl

private lemma aeval_codewordToPoly_eq_sum {R K : Type*} [CommRing R] [Field K] [Algebra R K]
    {n : ℕ} (v : Fin n → R) (x : K) :
    Polynomial.aeval x (codewordToPoly v) = ∑ i : Fin n, algebraMap R K (v i) * x ^ (i : ℕ) := by
  have hcp : codewordToPoly v = ∑ i : Fin n, Polynomial.monomial (i : ℕ) (v i) := by
    rw [codewordToPoly_def]; rfl
  rw [hcp, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [aeval_def, eval₂_monomial]

private lemma gf4_orderOf_cases (a : (GaloisField 2 2)ˣ) : orderOf a = 1 ∨ orderOf a = 3 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
  have ha3 : a ^ 3 = 1 := Units.ext <| by
    have hpow := FiniteField.pow_card_sub_one_eq_one (a : GaloisField 2 2) a.ne_zero
    simpa [hcard] using hpow
  exact (Nat.dvd_prime Nat.prime_three).mp (orderOf_dvd_iff_pow_eq_one.mpr ha3)

private lemma two_mul_rOf_add_mod_eq_zero {N : ℕ} (hN_pos : 0 < N) (hN_odd : Odd N) (s : ℕ) :
    (2 * ((((N + 1) / 2) * (N - s % N)) % N) + s) % N = 0 := by
  have hhalf : 2 * ((N + 1) / 2) = N + 1 := by
    obtain ⟨m, rfl⟩ := hN_odd; omega
  have hsN : s % N < N := Nat.mod_lt s hN_pos
  have hmul : 2 * (((N + 1) / 2) * (N - s % N)) + s = N * (N - s % N + s / N + 1) := by
    have hdiv := Nat.div_add_mod s N
    calc
      2 * (((N + 1) / 2) * (N - s % N)) + s
          = (2 * ((N + 1) / 2)) * (N - s % N) + (N * (s / N) + s % N) := by
        rw [mul_assoc]; conv_lhs => rhs; rw [← hdiv]
      _ = (N + 1) * (N - s % N) + (N * (s / N) + s % N) := by rw [hhalf]
      _ = N * (N - s % N) + (N - s % N + s % N) + N * (s / N) := by ring
      _ = N * (N - s % N) + N + N * (s / N) := by rw [Nat.sub_add_cancel hsN.le]
      _ = N * (N - s % N + s / N + 1) := by ring
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod, hmul,
    Nat.mul_mod_right]

private lemma sum_pow_two_char_two {K ι : Type*} [CommRing K] [CharP K 2] (S : Finset ι)
    (f : ι → K) : (∑ x ∈ S, f x) ^ 2 = ∑ x ∈ S, (f x) ^ 2 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]

/-- **$\mathbb{F}_4$ constacyclic DFT identity**: for odd `n` (`[NeZero n]`),
`a : (GaloisField 2 2)ˣ`, `t = orderOf a`, `N = t * n`, primitive `N`-th root `α : K`, and
`rOf N s = (((N + 1) / 2) * (N - s % N)) % N`, `algebraMap _ K (hermitianInner 2 u v)` equals
`∑ s ∈ constacyclicRootSetMod t n, (aeval (α ^ rOf N s) (codewordToPoly u)) ^ 2 *
  aeval (α ^ s) (codewordToPoly v)`. -/
theorem algebraMap_hermitianInner_eq_dft_sum {K : Type*} [Field K] [Algebra (GaloisField 2 2) K]
    {n : ℕ} [NeZero n] (hn_odd : Odd n) (a : (GaloisField 2 2)ˣ)
    (u v : Fin n → GaloisField 2 2) {α : K} (hα : IsPrimitiveRoot α (orderOf a * n)) :
    let t := orderOf a
    let N := t * n
    let rOf : ℕ → ℕ := fun s ↦ (((N + 1) / 2) * (N - s % N)) % N
    algebraMap (GaloisField 2 2) K (hermitianInner 2 u v) =
      ∑ s ∈ constacyclicRootSetMod t n,
        (Polynomial.aeval (α ^ rOf s) (codewordToPoly u)) ^ 2 *
          Polynomial.aeval (α ^ s) (codewordToPoly v) := by
  intro t N rOf
  have hcharK : CharP K 2 := (Algebra.charP_iff (GaloisField 2 2) K 2).mp inferInstance
  have ht_pos : 0 < t := orderOf_pos a
  have ht_odd : Odd t := by
    rcases gf4_orderOf_cases a with ht1 | ht3
    · rw [show t = 1 from ht1]; decide
    · rw [show t = 3 from ht3]; decide
  have hn_pos : 0 < n := NeZero.pos n
  have hN_pos : 0 < N := Nat.mul_pos ht_pos hn_pos
  have hN_odd : Odd N := ht_odd.mul hn_odd
  have hα_ne : α ≠ 0 := hα.ne_zero hN_pos.ne'
  have hα_mod : ∀ m : ℕ, α ^ (m % N) = α ^ m := fun m ↦ by
    conv_rhs => rw [← Nat.div_add_mod m N, pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul]
  have hn_cast : (n : K) = 1 := by
    obtain ⟨m, rfl⟩ := hn_odd
    have h2 : (2 : K) = 0 := (CharP.cast_eq_zero_iff K 2 2).mpr dvd_rfl
    push_cast; rw [h2, zero_mul, zero_add]
  have hinv_exp : ∀ (s : ℕ) (i j : Fin n),
      α ^ (2 * rOf s * (i : ℕ) + s * (j : ℕ)) = (α ^ s) ^ ((j : ℤ) - (i : ℤ)) := by
    intro s i j
    have hdvd : N ∣ 2 * rOf s + s :=
      Nat.dvd_of_mod_eq_zero (two_mul_rOf_add_mod_eq_zero hN_pos hN_odd s)
    obtain ⟨q, hq⟩ := hdvd
    have hprod1 : α ^ (2 * rOf s) * α ^ s = 1 := by
      rw [← pow_add, hq, pow_mul, hα.pow_eq_one, one_pow]
    have hinv : α ^ (2 * rOf s) = (α ^ s)⁻¹ := eq_inv_of_mul_eq_one_left hprod1
    rw [pow_add, pow_mul α (2 * rOf s) (i : ℕ), pow_mul α s (j : ℕ), hinv,
      ← zpow_natCast ((α ^ s)⁻¹), ← zpow_natCast (α ^ s),
      inv_zpow, ← zpow_neg, ← zpow_add₀ (pow_ne_zero s hα_ne), add_comm, ← sub_eq_add_neg]
  let φ := algebraMap (GaloisField 2 2) K
  have hterm : ∀ s : ℕ,
      (Polynomial.aeval (α ^ rOf s) (codewordToPoly u)) ^ 2 *
          Polynomial.aeval (α ^ s) (codewordToPoly v) =
        ∑ i : Fin n, ∑ j : Fin n, φ (u i ^ 2 * v j) * (α ^ s) ^ ((j : ℤ) - (i : ℤ)) := by
    intro s
    rw [aeval_codewordToPoly_eq_sum, aeval_codewordToPoly_eq_sum, sum_pow_two_char_two,
      Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_pow, ← pow_mul, ← pow_mul, map_mul, map_pow,
      show rOf s * ((i : ℕ) * 2) = 2 * rOf s * (i : ℕ) by ring, ← hinv_exp s i j, pow_add]
    ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hswap : ∀ i : Fin n,
      (∑ s ∈ constacyclicRootSetMod t n,
          ∑ j : Fin n, φ (u i ^ 2 * v j) * (α ^ s) ^ ((j : ℤ) - (i : ℤ))) =
        ∑ j : Fin n, φ (u i ^ 2 * v j) *
          ∑ s ∈ constacyclicRootSetMod t n, (α ^ s) ^ ((j : ℤ) - (i : ℤ)) := by
    intro i; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
  simp_rw [hswap]
  have hinner : ∀ i j : Fin n,
      (∑ s ∈ constacyclicRootSetMod t n, (α ^ s) ^ ((j : ℤ) - (i : ℤ))) =
        if j = i then 1 else 0 := by
    intro i j
    rw [constacyclicRootSetMod_def, Finset.sum_image (fun k₁ hk₁ k₂ hk₂ ↦
      rootSetMod_injOn ht_pos hk₁ hk₂)]
    have hrew : ∀ k : ℕ, (α ^ ((k * t + 1) % (t * n))) ^ ((j : ℤ) - (i : ℤ)) =
        α ^ ((j : ℤ) - (i : ℤ)) * ((α ^ t) ^ ((j : ℤ) - (i : ℤ))) ^ k := by
      intro k
      rw [show t * n = N from rfl, hα_mod (k * t + 1), pow_add, pow_one,
        mul_comm (α ^ (k * t)) α, mul_zpow, mul_comm k t, pow_mul, ← zpow_natCast (α ^ t) k,
        ← zpow_mul, mul_comm (k : ℤ), zpow_mul, zpow_natCast]
    simp_rw [hrew, ← Finset.mul_sum]
    by_cases hij : j = i
    · subst hij
      simp only [sub_self, zpow_zero, one_pow, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one, hn_cast, ite_true]
    · simp only [hij, ite_false]
      have hβ : IsPrimitiveRoot (α ^ t) n := by
        simpa [t, Nat.mul_div_cancel_left n (orderOf_pos a)] using
          hα.pow_of_dvd ht_pos.ne' ⟨n, rfl⟩
      set ω : K := (α ^ t) ^ ((j : ℤ) - (i : ℤ))
      have hω_ne1 : ω ≠ 1 := by
        intro h1
        obtain ⟨q, hq⟩ := (hβ.zpow_eq_one_iff_dvd ((j : ℤ) - (i : ℤ))).mp h1
        have hq0 : q = 0 := by
          have hi_lt : (i : ℤ) < n := Int.ofNat_lt.mpr i.2
          have hj_lt : (j : ℤ) < n := Int.ofNat_lt.mpr j.2
          have hpos : (0 : ℤ) ≤ i := Int.natCast_nonneg _
          have hjpos : (0 : ℤ) ≤ j := Int.natCast_nonneg _
          nlinarith
        have hji : (j : ℤ) = (i : ℤ) := by rw [hq0, mul_zero] at hq; omega
        exact hij (Fin.ext (Int.ofNat.inj hji))
      have hω_pow : ω ^ n = 1 := by
        dsimp [ω]
        rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hβ.pow_eq_one,
          one_zpow]
      have hgs := geom_sum_mul ω n
      rw [hω_pow, sub_self] at hgs
      have hsum0 : (∑ k ∈ Finset.range n, ω ^ k) = 0 :=
        (mul_eq_zero.mp hgs).resolve_right (sub_ne_zero.mpr hω_ne1)
      rw [hsum0, mul_zero]
  simp_rw [hinner]
  rw [hermitianInner_def, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [hji]) (fun hi ↦ (hi (Finset.mem_univ i)).elim)]
  simp [φ]

private lemma eq_of_add_mul_mod_eq {N : ℕ} {c m u v : ℕ} (hcop : Nat.Coprime N m)
    (hu : u < N) (hv : v < N) (h : (c + m * u) % N = (c + m * v) % N) : u = v := by
  have hz : ((c + m * u : ℕ) : ZMod N) = ((c + m * v : ℕ) : ZMod N) :=
    (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
  push_cast at hz
  have hmul : m * u ≡ m * v [MOD N] := (ZMod.natCast_eq_natCast_iff _ _ _).mp <| by
    push_cast; exact add_left_cancel hz
  have huv := Nat.ModEq.cancel_left_of_coprime hcop.gcd_eq_one hmul
  rwa [Nat.ModEq, Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hv] at huv

private lemma exists_mul_four_mod_eq_of_closed {N : ℕ} (hN_odd : Odd N)
    {A : Finset ℕ} (hAlt : ∀ s ∈ A, s < N) (hclosed : ∀ s ∈ A, (s * 4) % N ∈ A) :
    ∀ a₀ ∈ A, ∃ a₁ ∈ A, (a₁ * 4) % N = a₀ := by
  have hcop4 : Nat.Coprime N 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl]
    exact (Nat.coprime_two_right.mpr hN_odd).pow_right 2
  let f : A → A := fun x ↦ ⟨(x.1 * 4) % N, hclosed x.1 x.2⟩
  have hf_inj : Function.Injective f := by
    intro x y hxy
    have hxy' : (x.1 * 4) % N = (y.1 * 4) % N := congrArg Subtype.val hxy
    have hmod : 4 * x.1 ≡ 4 * y.1 [MOD N] := by
      simpa [Nat.ModEq, mul_comm 4] using hxy'
    have huv := Nat.ModEq.cancel_left_of_coprime hcop4.gcd_eq_one hmod
    rw [Nat.ModEq, Nat.mod_eq_of_lt (hAlt _ x.2), Nat.mod_eq_of_lt (hAlt _ y.2)] at huv
    exact Subtype.ext huv
  intro a₀ ha₀
  obtain ⟨⟨a₁, ha₁⟩, haeq⟩ := (Finite.injective_iff_surjective.mp hf_inj) ⟨a₀, ha₀⟩
  exact ⟨a₁, ha₁, congrArg Subtype.val haeq⟩

private lemma two_mul_add_ne_zero_iff_add_two_mul_ne_zero {N : ℕ} (hN_odd : Odd N)
    {A : Finset ℕ} (hAlt : ∀ s ∈ A, s < N) (hclosed : ∀ s ∈ A, (s * 4) % N ∈ A) (r : ℕ) :
    (∀ a₀ ∈ A, (r + 2 * a₀) % N ≠ 0) ↔ ∀ a₀ ∈ A, (2 * r + a₀) % N ≠ 0 := by
  have hcop2 : Nat.Coprime N 2 := Nat.coprime_two_right.mpr hN_odd
  constructor
  · intro h a₀ ha₀ h0
    obtain ⟨a₁, ha₁, ha₁_eq⟩ := exists_mul_four_mod_eq_of_closed hN_odd hAlt hclosed a₀ ha₀
    have hdvd : N ∣ 2 * (r + 2 * a₁) := by
      rw [Nat.dvd_iff_mod_eq_zero, mul_add, ← mul_assoc, show 2 * 2 = 4 by rfl, mul_comm 4 a₁,
        Nat.add_mod, ha₁_eq, ← Nat.mod_eq_of_lt (hAlt a₀ ha₀), ← Nat.add_mod]
      exact h0
    exact h a₁ ha₁ (Nat.mod_eq_zero_of_dvd (hcop2.dvd_of_dvd_mul_left hdvd))
  · intro h a₀ ha₀ h0
    have hmul0 : (2 * r + (a₀ * 4) % N) % N = 0 := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show 2 * r + a₀ * 4 = 2 * (r + 2 * a₀) by ring,
        Nat.mul_mod, h0, mul_zero, Nat.zero_mod]
    exact h ((a₀ * 4) % N) (hclosed a₀ ha₀) hmul0

/-- Exact defining set of the Hermitian dual of a defining-set constacyclic code of odd length `n`
over `GaloisField 2 2`: `(constacyclicCodeOfDefiningSet n α A)^{⊥_H}` equals
`constacyclicCodeOfDefiningSet n α (constacyclicHermitianDualSet (orderOf a * n) Ω A)`, where
`Ω = constacyclicRootSetMod (orderOf a) n`. -/
theorem hermitianDual_constacyclicCodeOfDefiningSet {K : Type*} [Field K]
    [Algebra (GaloisField 2 2) K] (hq4 : Nat.card (GaloisField 2 2) = 2 ^ 2) {n : ℕ}
    [NeZero n] (hn_odd : Odd n) (a : (GaloisField 2 2)ˣ) {α : K}
    (hα : IsPrimitiveRoot α (orderOf a * n)) (hαn : α ^ n = algebraMap _ K (a : GaloisField 2 2))
    {A : Finset ℕ} (hA_sub : A ⊆ constacyclicRootSetMod (orderOf a) n)
    (hA_closed : ∀ s ∈ A, (s * 4) % (orderOf a * n) ∈ A) :
    hermitianDual 2 hq4 (constacyclicCodeOfDefiningSet (F := GaloisField 2 2) n α A) =
      constacyclicCodeOfDefiningSet (F := GaloisField 2 2) n α
        (constacyclicHermitianDualSet (orderOf a * n)
          (constacyclicRootSetMod (orderOf a) n) A) := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  set t := orderOf a
  set N := t * n
  set Ω := constacyclicRootSetMod t n
  set A_dual := constacyclicHermitianDualSet N Ω A
  have ht_cases : t = 1 ∨ t = 3 := gf4_orderOf_cases a
  have ht_pos : 0 < t := orderOf_pos a
  have ht_odd : Odd t := by
    rcases ht_cases with ht1 | ht3
    · rw [ht1]; decide
    · rw [ht3]; decide
  have hn_pos : 0 < n := NeZero.pos n
  have hN_pos : 0 < N := Nat.mul_pos ht_pos hn_pos
  have : NeZero N := ⟨hN_pos.ne'⟩
  have hN_odd : Odd N := ht_odd.mul hn_odd
  have hcop2 : Nat.Coprime N 2 := Nat.coprime_two_right.mpr hN_odd
  have hcop4 : Nat.Coprime N 4 := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl]; exact hcop2.pow_right 2
  have hΩ_mem : ∀ s ∈ Ω, s < N ∧ s % t = 1 % t := fun s hs ↦
    (mem_constacyclicRootSetMod ht_pos hn_pos).mp hs
  have hA_lt : ∀ s ∈ A, s < N := fun s hs ↦ (hΩ_mem s (hA_sub hs)).1
  have hA_root : ∀ s ∈ A, (α ^ s) ^ n = algebraMap (GaloisField 2 2) K (a : GaloisField 2 2) :=
    fun s hs ↦ pow_n_eq_of_mod_orderOf hαn (hΩ_mem s (hA_sub hs)).2
  have hΩ_closed : ∀ s ∈ Ω, (s * 4) % N ∈ Ω := fun s hs ↦ by
    refine (mem_constacyclicRootSetMod ht_pos hn_pos).mpr ⟨Nat.mod_lt _ hN_pos, ?_⟩
    rw [Nat.mod_mod_of_dvd _ (dvd_mul_right t n)]
    have hsmod := (hΩ_mem s hs).2
    change (s * 4) % t = 1 % t
    rcases ht_cases with ht1 | ht3
    · rw [ht1, Nat.mod_one, Nat.mod_one]
    · rw [ht3, Nat.mul_mod, show s % 3 = 1 % 3 by rwa [← ht3]]
  have hA_dual_sub : A_dual ⊆ Ω := Finset.filter_subset _ _
  have hA_dual_lt : ∀ s ∈ A_dual, s < N := fun s hs ↦ (hΩ_mem s (hA_dual_sub hs)).1
  have hA_dual_root :
      ∀ s ∈ A_dual, (α ^ s) ^ n = algebraMap (GaloisField 2 2) K (a : GaloisField 2 2) :=
    fun s hs ↦ pow_n_eq_of_mod_orderOf hαn (hΩ_mem s (hA_dual_sub hs)).2
  have hA_dual_closed : ∀ r ∈ A_dual, (r * 4) % N ∈ A_dual := by
    intro r hr
    dsimp [A_dual] at hr ⊢
    rw [constacyclicHermitianDualSet_def, Finset.mem_filter] at hr ⊢
    refine ⟨hΩ_closed r hr.1, fun a₀ ha₀ h0 ↦ ?_⟩
    obtain ⟨a₁, ha₁, ha₁_eq⟩ := exists_mul_four_mod_eq_of_closed hN_odd hA_lt hA_closed a₀ ha₀
    have ha₁_mod : a₁ * 4 ≡ a₀ [MOD N] := by
      rw [Nat.ModEq, ha₁_eq, Nat.mod_eq_of_lt (hA_lt a₀ ha₀)]
    have hmod_eq : 4 * (r + 2 * a₁) ≡ (r * 4) % N + 2 * a₀ [MOD N] := by
      rw [mul_add, mul_comm 4 r, show 4 * (2 * a₁) = 2 * (a₁ * 4) by ring]
      exact Nat.ModEq.add (Nat.mod_modEq (r * 4) N).symm (ha₁_mod.mul_left 2)
    have hdvd : N ∣ 4 * (r + 2 * a₁) := by
      rw [Nat.dvd_iff_mod_eq_zero, hmod_eq]; exact h0
    exact hr.2 a₁ ha₁ (Nat.mod_eq_zero_of_dvd (hcop4.dvd_of_dvd_mul_left hdvd))
  have hcard_f4 : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, hq4]; norm_num
  have hle :
      constacyclicCodeOfDefiningSet (F := GaloisField 2 2) n α A_dual ≤
        hermitianDual 2 hq4 (constacyclicCodeOfDefiningSet (F := GaloisField 2 2) n α A) := by
    intro u hu
    rw [mem_hermitianDual]
    intro v hv
    apply (algebraMap (GaloisField 2 2) K).injective
    rw [map_zero, algebraMap_hermitianInner_eq_dft_sum hn_odd a u v hα]
    refine Finset.sum_eq_zero fun s hsΩ ↦ ?_
    by_cases hsA : s ∈ A
    · rw [mem_constacyclicCodeOfDefiningSet] at hv
      rw [hv s hsA, mul_zero]
    · set r := (((N + 1) / 2) * (N - s % N)) % N
      have hr_lt : r < N := Nat.mod_lt _ hN_pos
      have hr_mod : (2 * r + s) % N = 0 := two_mul_rOf_add_mod_eq_zero hN_pos hN_odd s
      have hr_mem_Ω : r ∈ Ω := by
        refine (mem_constacyclicRootSetMod ht_pos hn_pos).mpr ⟨hr_lt, ?_⟩
        have ht_dvd_sum : t ∣ 2 * r + s :=
          (dvd_mul_right t n).trans (Nat.dvd_of_mod_eq_zero hr_mod)
        have hs_mod := (hΩ_mem s hsΩ).2
        change r % t = 1 % t
        rcases ht_cases with ht1 | ht3
        · rw [ht1, Nat.mod_one, Nat.mod_one]
        · have ht_dvd_sum' : (2 * r + s) % 3 = 0 := by
            simpa [t, ht3] using Nat.mod_eq_zero_of_dvd ht_dvd_sum
          have hs_mod' : s % 3 = 1 := by simpa [t, ht3] using hs_mod
          rw [ht3]
          omega
      have hr_not : ∀ a₀ ∈ A, (2 * r + a₀) % N ≠ 0 := by
        intro a₀ ha₀ h0
        have hs_eq_a₀ : s = a₀ := eq_of_add_mul_mod_eq (Nat.coprime_one_right N)
          (hΩ_mem s hsΩ).1 (hA_lt a₀ ha₀) (by simpa [one_mul] using hr_mod.trans h0.symm)
        exact hsA (hs_eq_a₀ ▸ ha₀)
      have hr_mem_A_dual : r ∈ A_dual := by
        dsimp [A_dual]
        rw [constacyclicHermitianDualSet_def, Finset.mem_filter]
        exact ⟨hr_mem_Ω, (two_mul_add_ne_zero_iff_add_two_mul_ne_zero hN_odd hA_lt
          hA_closed r).mpr hr_not⟩
      rw [mem_constacyclicCodeOfDefiningSet] at hu
      rw [hu r hr_mem_A_dual]
      simp
  let negTwo : ℕ → ℕ := fun a₀ ↦ (N - (2 * a₀) % N) % N
  have hnegTwo_spec : ∀ a₀ ∈ A, negTwo a₀ ∈ Ω ∧ (negTwo a₀ + 2 * a₀) % N = 0 := by
    intro a₀ ha₀
    have hsum0 : (negTwo a₀ + 2 * a₀) % N = 0 := by
      have hlt : (2 * a₀) % N < N := Nat.mod_lt _ hN_pos
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have hadd : N - (2 * a₀) % N + 2 * a₀ = N * (1 + (2 * a₀) / N) := by
        have hdiv := Nat.div_add_mod (2 * a₀) N
        have hmul : N * (1 + (2 * a₀) / N) = N + N * ((2 * a₀) / N) := by ring
        rw [hmul]; omega
      rw [hadd, Nat.mul_mod_right]
    refine ⟨(mem_constacyclicRootSetMod ht_pos hn_pos).mpr ⟨Nat.mod_lt _ hN_pos, ?_⟩, hsum0⟩
    have ht_dvd_sum : t ∣ negTwo a₀ + 2 * a₀ :=
      (dvd_mul_right t n).trans (Nat.dvd_of_mod_eq_zero hsum0)
    have ha₀_mod := (hΩ_mem a₀ (hA_sub ha₀)).2
    change negTwo a₀ % t = 1 % t
    rcases ht_cases with ht1 | ht3
    · rw [ht1, Nat.mod_one, Nat.mod_one]
    · have ht_dvd_sum' : (negTwo a₀ + 2 * a₀) % 3 = 0 := by
        simpa [t, ht3] using Nat.mod_eq_zero_of_dvd ht_dvd_sum
      have ha₀_mod' : a₀ % 3 = 1 := by simpa [t, ht3] using ha₀_mod
      rw [ht3]
      omega
  have hsdiff : Ω \ A_dual = A.image negTwo := by
    ext r
    simp only [Finset.mem_sdiff, A_dual, constacyclicHermitianDualSet_def, Finset.mem_filter,
      not_and, not_forall, Classical.not_not, Finset.mem_image]
    constructor
    · rintro ⟨hrΩ, hEx⟩
      obtain ⟨a₀, ha₀, h0⟩ := hEx hrΩ
      refine ⟨a₀, ha₀, ?_⟩
      have hr_lt := (hΩ_mem r hrΩ).1
      rw [Nat.add_mod, Nat.mod_eq_of_lt hr_lt] at h0
      have hsub_lt : (2 * a₀) % N < N := Nat.mod_lt _ hN_pos
      by_cases h0' : (2 * a₀) % N = 0
      · rw [h0', add_zero, Nat.mod_eq_of_lt hr_lt] at h0
        simp [negTwo, h0', h0]
      · have hsum_pos : 0 < r + (2 * a₀) % N := by omega
        have hsum_lt : r + (2 * a₀) % N < 2 * N := by omega
        obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h0
        have hk1 : k = 1 := by
          rcases k with _ | _ | k
          · omega
          · rfl
          · exfalso; nlinarith
        have hsum_eq : r + (2 * a₀) % N = N := by rw [hk, hk1, mul_one]
        have hneq : r = N - (2 * a₀) % N := by omega
        simp [negTwo, ← hneq, Nat.mod_eq_of_lt hr_lt]
    · rintro ⟨a₀, ha₀, rfl⟩
      exact ⟨(hnegTwo_spec a₀ ha₀).1, fun _ ↦ ⟨a₀, ha₀, (hnegTwo_spec a₀ ha₀).2⟩⟩
  have hnegTwo_inj : Set.InjOn negTwo A := by
    intro a₁ ha₁ a₂ ha₂ heq
    have h1 := (hnegTwo_spec a₁ ha₁).2
    have h2 := (hnegTwo_spec a₂ ha₂).2
    rw [heq] at h1
    exact eq_of_add_mul_mod_eq hcop2 (hA_lt a₁ ha₁) (hA_lt a₂ ha₂) (h1.trans h2.symm)
  have hcard_dual : A_dual.card + A.card = n := by
    have hsdiff_card : (Ω \ A_dual).card + A_dual.card = Ω.card :=
      Finset.card_sdiff_add_card_eq_card hA_dual_sub
    rw [hsdiff, Finset.card_image_of_injOn hnegTwo_inj,
      show Ω.card = n from card_constacyclicRootSetMod ht_pos] at hsdiff_card
    omega
  have hdim_C :
      Module.finrank (GaloisField 2 2)
          (constacyclicCodeOfDefiningSet (F := GaloisField 2 2) n α A) =
        n - A.card :=
    finrank_constacyclicCodeOfDefiningSet hα hA_lt
      (by simpa [hcard_f4] using hA_closed) hA_root
  have hdim_dual_code :
      Module.finrank (GaloisField 2 2)
          (constacyclicCodeOfDefiningSet (F := GaloisField 2 2) n α A_dual) =
        n - A_dual.card :=
    finrank_constacyclicCodeOfDefiningSet hα hA_dual_lt
      (by simpa [hcard_f4] using hA_dual_closed) hA_dual_root
  have hdim_sum := finrank_add_finrank_hermitianDual hq4
    (constacyclicCodeOfDefiningSet (F := GaloisField 2 2) n α A)
  rw [Fintype.card_fin, hdim_C] at hdim_sum
  have hA_le_n : A.card ≤ n := by
    have hle_card : A.card ≤ Ω.card := Finset.card_le_card hA_sub
    rwa [show Ω.card = n from card_constacyclicRootSetMod ht_pos] at hle_card
  exact (Submodule.eq_of_le_of_finrank_eq hle (by omega)).symm

/-- Sufficient defining-set condition for Hermitian dual containment: if `A ⊆ Ω` is `4`-closed and
`(s + 2 * a₀) % (orderOf a * n) ≠ 0` for all `s, a₀ ∈ A`, then
`hermitianDual 2 hq4 (constacyclicCodeOfDefiningSet n α A) ≤
  constacyclicCodeOfDefiningSet n α A`. -/
theorem hermitianDual_le_constacyclicCodeOfDefiningSet {K : Type*} [Field K]
    [Algebra (GaloisField 2 2) K] (hq4 : Nat.card (GaloisField 2 2) = 2 ^ 2) {n : ℕ}
    [NeZero n] (hn_odd : Odd n) (a : (GaloisField 2 2)ˣ) {α : K}
    (hα : IsPrimitiveRoot α (orderOf a * n)) (hαn : α ^ n = algebraMap _ K (a : GaloisField 2 2))
    {A : Finset ℕ} (hA_sub : A ⊆ constacyclicRootSetMod (orderOf a) n)
    (hA_closed : ∀ s ∈ A, (s * 4) % (orderOf a * n) ∈ A)
    (hdisj : ∀ s ∈ A, ∀ a₀ ∈ A, (s + 2 * a₀) % (orderOf a * n) ≠ 0) :
    hermitianDual 2 hq4 (constacyclicCodeOfDefiningSet (F := GaloisField 2 2) n α A) ≤
      constacyclicCodeOfDefiningSet (F := GaloisField 2 2) n α A := by
  rw [hermitianDual_constacyclicCodeOfDefiningSet hq4 hn_odd a hα hαn hA_sub hA_closed]
  refine constacyclicCodeOfDefiningSet_antitone n α fun s hs ↦ ?_
  rw [constacyclicHermitianDualSet_def, Finset.mem_filter]
  exact ⟨hA_sub hs, hdisj s hs⟩

/-- Strict Hermitian dual containment (`hermitianDual < C`) whenever the hypotheses of
`hermitianDual_le_constacyclicCodeOfDefiningSet` hold together with `2 * A.card < n`. -/
theorem hermitianDual_lt_constacyclicCodeOfDefiningSet {K : Type*} [Field K]
    [Algebra (GaloisField 2 2) K] (hq4 : Nat.card (GaloisField 2 2) = 2 ^ 2) {n : ℕ}
    [NeZero n] (hn_odd : Odd n) (a : (GaloisField 2 2)ˣ) {α : K}
    (hα : IsPrimitiveRoot α (orderOf a * n)) (hαn : α ^ n = algebraMap _ K (a : GaloisField 2 2))
    {A : Finset ℕ} (hA_sub : A ⊆ constacyclicRootSetMod (orderOf a) n)
    (hA_closed : ∀ s ∈ A, (s * 4) % (orderOf a * n) ∈ A)
    (hdisj : ∀ s ∈ A, ∀ a₀ ∈ A, (s + 2 * a₀) % (orderOf a * n) ≠ 0)
    (hcard : 2 * A.card < n) :
    hermitianDual 2 hq4 (constacyclicCodeOfDefiningSet (F := GaloisField 2 2) n α A) <
      constacyclicCodeOfDefiningSet (F := GaloisField 2 2) n α A := by
  classical
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite _
  have hle := hermitianDual_le_constacyclicCodeOfDefiningSet hq4 hn_odd a hα hαn hA_sub hA_closed
    hdisj
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  have ht_pos : 0 < orderOf a := orderOf_pos a
  have : NeZero (orderOf a * n) := ⟨(Nat.mul_pos ht_pos (NeZero.pos n)).ne'⟩
  have hA_lt : ∀ s ∈ A, s < orderOf a * n := fun s hs ↦
    ((mem_constacyclicRootSetMod ht_pos (NeZero.pos n)).mp (hA_sub hs)).1
  have hA_root : ∀ s ∈ A, (α ^ s) ^ n = algebraMap (GaloisField 2 2) K (a : GaloisField 2 2) :=
    fun s hs ↦ pow_n_eq_of_mod_orderOf hαn
      ((mem_constacyclicRootSetMod ht_pos (NeZero.pos n)).mp (hA_sub hs)).2
  have hcard_f4 : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, hq4]; norm_num
  have hdim_C :
      Module.finrank (GaloisField 2 2)
          (constacyclicCodeOfDefiningSet (F := GaloisField 2 2) n α A) =
        n - A.card :=
    finrank_constacyclicCodeOfDefiningSet hα hA_lt
      (by simpa [hcard_f4] using hA_closed) hA_root
  have hdim_sum := finrank_add_finrank_hermitianDual hq4
    (constacyclicCodeOfDefiningSet (F := GaloisField 2 2) n α A)
  rw [heq, Fintype.card_fin, hdim_C] at hdim_sum
  omega

end F4HermitianDualDFT

end Papers.arxiv_2403_04600

