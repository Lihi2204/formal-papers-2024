/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Behrooz Mosallaei, Farzaneh Ghanbari,
   Sepideh Farivar, Vahid Nourozi, "Goppa Codes: Key to High Efficiency and Reliability in
   Communications", arXiv:2404.08132 (v1), https://arxiv.org/abs/2404.08132. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2404_08132/README.md.
-/

public import PaperLib.FieldTheory.FunctionField.GarciaTafazolian
public import PaperLib.FieldTheory.FunctionField.GoppaCode
public import Papers.arxiv_2404_08132.Curve

import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.FieldTheory.FunctionField.Divisor.Conorm
import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Kummer
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order

/-!
# Rational Places and Maximality of `y ^ q + y = x ^ ((q + 1) / 2)`

This module classifies and counts the `k`-rational places of the Fuhrmann–Garcia–Torres maximal
curve `𝒳 : y ^ q + y = x ^ ((q + 1) / 2)` over a finite field `k` of cardinality `q ^ 2` with `q`
odd, proves Hasse–Weil maximality, establishes the principal divisor relation
`div(x ^ ((q ^ 2 + 1) / 2) - x) = D - ((q ^ 3 + q) / 2) P_∞`, refutes the paper's stated bound
`n ≤ 3/2 (q^2 + 1)`, and supplies a concrete `q = 3` (`GaloisField 3 2`) witness.

## Main declarations

* `Papers.arxiv_2404_08132.AffinePoint`: affine `k`-rational solutions
  `(a, b) ∈ k × k` of `b ^ q + b = a ^ ((q + 1) / 2)`.
* `Papers.arxiv_2404_08132.natCard_affinePoint_eq`:
  `Nat.card (AffinePoint k q) = (q ^ 3 + q) / 2`.
* `Papers.arxiv_2404_08132.affinePlace`, `Papers.arxiv_2404_08132.affinePointEquiv`,
  `Papers.arxiv_2404_08132.degreeOnePlaceEquiv`: explicit bijection between affine solutions
  and non-infinite degree-`1` places, and `Option (AffinePoint k q) ≃ {P // P.degree = 1}`.
* `Papers.arxiv_2404_08132.natCard_degree_one_places`,
  `Papers.arxiv_2404_08132.isHasseWeilMaximal_curve`: exact count `(q ^ 3 + q + 2) / 2` and
  Hasse–Weil maximality.
* `Papers.arxiv_2404_08132.not_natCard_rationalPlaces_le_three_halves`,
  `Papers.arxiv_2404_08132.not_natCard_affinePoint_le_three_halves`: disproofs of the stated
  bound `n ≤ (3 / 2) * (q ^ 2 + 1)`.
* `Papers.arxiv_2404_08132.affineEvalDivisor`,
  `Papers.arxiv_2404_08132.principal_genX_pow_sub_genX`: evaluation divisor `D` of affine
  rational places and `div(x ^ ((q ^ 2 + 1) / 2) - x) = D - deg(D) P_∞`.
* `Papers.arxiv_2404_08132.witness_q3_points_and_genus`: concrete joint witness at `q = 3`.

## Source correspondence

* `access.tex`: Section 1 (lines 89–105), Section 3 standing setup
  (lines 161, 173), and Section 4 `Example 4.3`–`Example 4.4` point-count remarks (lines 344, 348).
-/

public section

namespace Papers.arxiv_2404_08132

noncomputable section

open Polynomial
open scoped IntermediateField
open TauCeti TauCeti.AlgebraicGeometry PaperLib.FunctionField

/-! ### 1. Affine rational points and finite-field counting -/

section AffineCounting

private lemma three_le_of_odd {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) : 3 ≤ q := by
  have h1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  obtain ⟨r, rfl⟩ := hq_odd
  omega

private lemma natCast_eq_zero_of_sq {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) : (q : k) = 0 := by
  let _ := Fintype.ofFinite k
  obtain ⟨n, hp, hcard⟩ := FiniteField.card k (ringChar k)
  have hdvd : ringChar k ∣ q ^ 2 := by
    rw [← Nat.card_eq_fintype_card, hq] at hcard
    exact ⟨ringChar k ^ ((n : ℕ) - 1), by
      rw [← pow_succ', Nat.sub_add_cancel n.pos, hcard]⟩
  exact (CharP.cast_eq_zero_iff k (ringChar k) q).mpr (hp.dvd_of_dvd_pow hdvd)

private lemma exists_prime_pow_of_sq {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) :
    ∃ p n : ℕ, Nat.Prime p ∧ 0 < n ∧ CharP k p ∧ q = p ^ n := by
  let _ := Fintype.ofFinite k
  obtain ⟨m, hp, hcard⟩ := FiniteField.card k (ringChar k)
  rw [← Nat.card_eq_fintype_card, hq] at hcard
  have hq0 : q ≠ 0 := FiniteField.ne_zero_of_natCard_eq_sq hq
  have hfac : (m : ℕ) = 2 * q.factorization (ringChar k) := by
    have hf := congrArg (fun x : ℕ ↦ x.factorization (ringChar k)) hcard
    rw [Nat.factorization_pow, Nat.factorization_pow] at hf
    simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, hp.factorization_self, mul_one] at hf
    exact hf.symm
  let n : ℕ := q.factorization (ringChar k)
  have hqeq : q = ringChar k ^ n := by
    apply Nat.pow_left_injective (by decide : 2 ≠ 0)
    calc q ^ 2 = ringChar k ^ (m : ℕ) := hcard
      _ = ringChar k ^ (2 * n) := by rw [hfac]
      _ = (ringChar k ^ n) ^ 2 := by rw [mul_comm, pow_mul]
  have hnpos : 0 < n := by
    have h1 := FiniteField.one_lt_of_natCard_eq_sq hq
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hqeq, hn0, pow_zero] at h1
    omega
  exact ⟨ringChar k, n, hp, hnpos, inferInstance, hqeq⟩

private lemma poly_sub_pow_q {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) (b : k) :
    (X - C b : k[X]) ^ q = X ^ q - C (b ^ q) := by
  obtain ⟨p, n, hp, _, hchar, rfl⟩ := exists_prime_pow_of_sq hq
  have : Fact p.Prime := ⟨hp⟩
  rw [sub_eq_add_neg, add_pow_char_pow, ← C_neg, ← C_pow, hq_odd.neg_pow, C_neg,
    ← sub_eq_add_neg]

private lemma X_pow_q_sub_X_dvd {k : Type*} [Field k] (q : ℕ) (hq1 : 1 ≤ q) :
    (X ^ q - X : k[X]) ∣ (X ^ (q ^ 2) - X : k[X]) := by
  have hfac1 : (X ^ q - X : k[X]) = X * (X ^ (q - 1) - 1) := by
    rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hq1]
  have hfac2 : (X ^ (q ^ 2) - X : k[X]) = X * ((X ^ (q - 1)) ^ (q + 1) - 1 ^ (q + 1)) := by
    rw [one_pow, ← pow_mul, mul_sub, mul_one, ← pow_succ',
      show (q - 1) * (q + 1) + 1 = q ^ 2 by zify [hq1]; ring]
  rw [hfac1, hfac2]
  exact mul_dvd_mul_left X (sub_dvd_pow_sub_pow (X ^ (q - 1) : k[X]) 1 (q + 1))

private lemma X_pow_half_sq_succ_sub_X_dvd {k : Type*} [Field k] {q : ℕ}
    (hq1 : 1 ≤ q) (hq_odd : Odd q) :
    (X ^ ((q ^ 2 + 1) / 2) - X : k[X]) ∣ (X ^ (q ^ 2) - X : k[X]) := by
  obtain ⟨r, rfl⟩ := hq_odd
  have hm : 2 * (((2 * r + 1) ^ 2 - 1) / 2) = (2 * r + 1) ^ 2 - 1 := by
    have h4 : (2 * r + 1) ^ 2 - 1 = 2 * (2 * r ^ 2 + 2 * r) := by
      zify [show 1 ≤ (2 * r + 1) ^ 2 by nlinarith]; ring
    rw [h4]; omega
  have h1le : 1 ≤ (2 * r + 1) ^ 2 := by nlinarith
  have hpow : ((2 * r + 1) ^ 2 + 1) / 2 = ((2 * r + 1) ^ 2 - 1) / 2 + 1 := by omega
  have hfac1 : (X ^ (((2 * r + 1) ^ 2 + 1) / 2) - X : k[X]) =
      X * (X ^ (((2 * r + 1) ^ 2 - 1) / 2) - 1) := by
    rw [hpow, mul_sub, mul_one, ← pow_succ']
  have hfac2 : (X ^ ((2 * r + 1) ^ 2) - X : k[X]) =
      X * ((X ^ (((2 * r + 1) ^ 2 - 1) / 2)) ^ 2 - 1 ^ 2) := by
    rw [one_pow, ← pow_mul, mul_sub, mul_one, ← pow_succ', mul_comm _ 2, hm,
      Nat.sub_add_cancel h1le]
  rw [hfac1, hfac2]
  exact mul_dvd_mul_left X (sub_dvd_pow_sub_pow (X ^ (((2 * r + 1) ^ 2 - 1) / 2) : k[X]) 1 2)

private lemma splits_and_nodup_of_dvd_card_sub {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) {f : k[X]} (hdvd : f ∣ X ^ (q ^ 2) - X) :
    f.Splits ∧ f.roots.Nodup := by
  let _ := Fintype.ofFinite k
  have hf_card : (X ^ Fintype.card k - X : k[X]) = X ^ (q ^ 2) - X := by
    rw [← Nat.card_eq_fintype_card, hq]
  have hlt : 1 < Fintype.card k := Fintype.one_lt_card
  have hne : (X ^ (q ^ 2) - X : k[X]) ≠ 0 := by
    rw [← hf_card]
    intro h
    have hd := natDegree_X_pow_sub_X (R := k) hlt
    rw [h, natDegree_zero] at hd
    omega
  have hspl : (X ^ (q ^ 2) - X : k[X]).Splits := by
    rw [← hf_card, splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      natDegree_X_pow_sub_X hlt]
    exact Finset.card_univ
  have hsep : (X ^ (q ^ 2) - X : k[X]).Separable := by
    have hq0 : (q ^ 2 : k) = 0 := by
      rw [natCast_eq_zero_of_sq hq, zero_pow (by decide)]
    have hder : derivative (X ^ (q ^ 2) - X : k[X]) = -1 := by
      simp [derivative_sub, derivative_X_pow, hq0]
    change IsCoprime _ (derivative _)
    rw [hder]
    exact IsCoprime.neg_right isCoprime_one_right
  exact ⟨hspl.of_dvd hne hdvd, nodup_roots (hsep.of_dvd hdvd)⟩

/-- Affine `k`-rational solutions `(a, b) ∈ k × k` of `b ^ q + b = a ^ ((q + 1) / 2)`. -/
abbrev AffinePoint (k : Type*) [Field k] (q : ℕ) : Type _ :=
  {ab : k × k // ab.2 ^ q + ab.2 = ab.1 ^ ((q + 1) / 2)}

noncomputable instance instFintypeAffinePoint {k : Type*} [Field k] [Finite k] {q : ℕ} :
    Fintype (AffinePoint k q) :=
  let _ := Fintype.ofFinite k
  Fintype.ofFinite _

/-- The subfield of `k` fixed by the `q`-Frobenius has cardinality `q`. -/
theorem natCard_fixed_qFrobenius (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) : Nat.card {u : k // u ^ q = u} = q := by
  classical
  let _ := Fintype.ofFinite k
  have h1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  have ⟨hspl, hnodup⟩ := splits_and_nodup_of_dvd_card_sub hq (X_pow_q_sub_X_dvd (k := k) q h1.le)
  have hne : (X ^ q - X : k[X]) ≠ 0 := fun h ↦ by
    have hc := congrArg (fun p : k[X] ↦ p.coeff 1) h
    simp [coeff_X_pow, h1.ne] at hc
  have hdeg : (X ^ q - X : k[X]).natDegree = q := by
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
    rw [degree_neg, degree_X, degree_X_pow]
    exact_mod_cast h1
  have hroots : ((X ^ q - X : k[X]).roots.toFinset : Finset k) =
      Finset.univ.filter (fun u : k ↦ u ^ q = u) := by
    ext u
    simp [mem_roots hne, sub_eq_zero]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← hroots,
    Multiset.toFinset_card_of_nodup hnodup, splits_iff_card_roots.mp hspl, hdeg]

private def fqAddTraceHom (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) : k →+ k :=
  (FiniteField.qFrobeniusEquiv k q hq).toRingHom.toAddMonoidHom + AddMonoidHom.id k

private lemma fqAddTraceHom_apply {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (b : k) : fqAddTraceHom k q hq b = b ^ q + b := by
  simp [fqAddTraceHom, FiniteField.qFrobeniusEquiv_apply]

private lemma ker_fqAddTraceHom {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) :
    (fqAddTraceHom k q hq).ker = traceZeroSubgroup k q hq := by
  ext b
  simp [fqAddTraceHom_apply, mem_traceZeroSubgroup_iff]

private lemma fqAddTraceHom_pow_q {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (b : k) :
    (fqAddTraceHom k q hq b) ^ q = fqAddTraceHom k q hq b := by
  rw [fqAddTraceHom_apply, ← FiniteField.qFrobeniusEquiv_apply hq (b ^ q + b), map_add,
    ← FiniteField.qFrobeniusEquiv_apply hq b, FiniteField.qFrobeniusEquiv_involutive hq b,
    FiniteField.qFrobeniusEquiv_apply, add_comm]

/-- An element `u ∈ k` is of the form `b ^ q + b` iff `u ^ q = u`. -/
theorem exists_pow_add_self_eq_iff (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) {u : k} :
    (∃ b : k, b ^ q + b = u) ↔ u ^ q = u := by
  classical
  let _ := Fintype.ofFinite k
  constructor
  · rintro ⟨b, rfl⟩
    simpa [fqAddTraceHom_apply] using fqAddTraceHom_pow_q hq b
  · intro hu
    let S₁ : Finset k := Finset.univ.filter (· ∈ (fqAddTraceHom k q hq).range)
    let S₂ : Finset k := Finset.univ.filter (fun v : k ↦ v ^ q = v)
    have hcard_k : Fintype.card k = S₁.card * q := by
      have hfib : (Finset.univ : Finset k).card =
          ∑ v ∈ S₁, ((Finset.univ : Finset k).filter (fun b ↦ fqAddTraceHom k q hq b = v)).card :=
        Finset.card_eq_sum_card_fiberwise fun b _ ↦ by
          simp [S₁]
      have hterm : ∀ v ∈ S₁,
          ((Finset.univ : Finset k).filter (fun b ↦ fqAddTraceHom k q hq b = v)).card = q := by
        intro v hv
        obtain ⟨b₀, hb₀⟩ := (Finset.mem_filter.mp hv).2
        let e : traceZeroSubgroup k q hq ≃
            ((Finset.univ : Finset k).filter (fun b ↦ fqAddTraceHom k q hq b = v)) :=
          { toFun := fun c ↦ ⟨b₀ + c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [map_add, hb₀, fqAddTraceHom_apply, (mem_traceZeroSubgroup_iff hq).mp c.2,
                add_zero]⟩⟩
            invFun := fun b ↦ ⟨b.1 - b₀, by
              rw [mem_traceZeroSubgroup_iff, ← fqAddTraceHom_apply hq, map_sub,
                (Finset.mem_filter.mp b.2).2, hb₀, sub_self]⟩
            left_inv := fun c ↦ Subtype.ext (by simp)
            right_inv := fun b ↦ Subtype.ext (by simp) }
        rw [← Fintype.card_coe, Fintype.card_congr e.symm, ← Nat.card_eq_fintype_card,
          natCard_traceZeroSubgroup k q hq hq_odd]
      rw [← Finset.card_univ, hfib, Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
    rw [← Nat.card_eq_fintype_card, hq] at hcard_k
    have hq_pos : 0 < q := by have := three_le_of_odd hq hq_odd; omega
    have hcard₁ : S₁.card = q := mul_right_cancel₀ hq_pos.ne' (by linarith)
    have hsub : S₁ ⊆ S₂ := by
      intro v hv
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨hv.1, ?_⟩
      obtain ⟨b, rfl⟩ := hv.2
      exact fqAddTraceHom_pow_q hq b
    have hcard₂ : S₂.card = q := by
      simpa [S₂, Nat.card_eq_fintype_card, Fintype.card_subtype] using
        natCard_fixed_qFrobenius k q hq
    have heqS : S₁ = S₂ := Finset.eq_of_subset_of_card_le hsub (by rw [hcard₁, hcard₂])
    have huS : u ∈ S₁ := by
      rw [heqS, Finset.mem_filter]
      exact ⟨Finset.mem_univ u, hu⟩
    rw [Finset.mem_filter] at huS
    obtain ⟨b, hb⟩ := huS.2
    exact ⟨b, by rwa [← fqAddTraceHom_apply hq b]⟩

/-- An abscissa `a ∈ k` has an affine lift `b ^ q + b = a ^ ((q + 1) / 2)` iff
`a ^ ((q ^ 2 + 1) / 2) = a`. -/
theorem exists_affinePoint_snd_iff (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) {a : k} :
    (∃ b : k, b ^ q + b = a ^ ((q + 1) / 2)) ↔ a ^ ((q ^ 2 + 1) / 2) = a := by
  rw [exists_pow_add_self_eq_iff k q hq hq_odd]
  have h3 : 3 ≤ q := three_le_of_odd hq hq_odd
  by_cases ha : a = 0
  · subst ha
    have h1 : (q + 1) / 2 ≠ 0 := by omega
    have h2 : (q ^ 2 + 1) / 2 ≠ 0 := by
      have : 9 ≤ q ^ 2 := by nlinarith
      omega
    simp [zero_pow h1, zero_pow h2, zero_pow (by omega : q ≠ 0)]
  · have hexp : (q + 1) / 2 * q = (q ^ 2 - 1) / 2 + (q + 1) / 2 := by
      obtain ⟨r, rfl⟩ := hq_odd
      have hsub : (2 * r + 1) ^ 2 - 1 = 4 * r ^ 2 + 4 * r := by
        zify [show 1 ≤ (2 * r + 1) ^ 2 by nlinarith]; ring
      have h1 : (2 * r + 1 + 1) / 2 = r + 1 := by omega
      have h2 : ((2 * r + 1) ^ 2 - 1) / 2 = 2 * r ^ 2 + 2 * r := by rw [hsub]; omega
      rw [h1, h2]; ring
    have hexp2 : (q ^ 2 + 1) / 2 = (q ^ 2 - 1) / 2 + 1 := by
      obtain ⟨r, rfl⟩ := hq_odd
      have : (2 * r + 1) ^ 2 ≥ 1 := by nlinarith
      omega
    rw [← pow_mul, hexp, hexp2, pow_add, pow_add, pow_one]
    have hnz1 : a ^ ((q + 1) / 2) ≠ 0 := pow_ne_zero _ ha
    constructor
    · intro h
      have h1 : a ^ ((q ^ 2 - 1) / 2) = 1 :=
        mul_right_cancel₀ hnz1 (by simpa [one_mul] using h)
      rw [h1, one_mul]
    · intro h
      have h1 : a ^ ((q ^ 2 - 1) / 2) = 1 :=
        mul_right_cancel₀ ha (by simpa [one_mul] using h)
      rw [h1, one_mul]

/-- The set of valid abscissae `{a : k // a ^ ((q ^ 2 + 1) / 2) = a}` has cardinality
`(q ^ 2 + 1) / 2`. -/
theorem natCard_affineBase_eq (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) :
    Nat.card {a : k // a ^ ((q ^ 2 + 1) / 2) = a} = (q ^ 2 + 1) / 2 := by
  classical
  let _ := Fintype.ofFinite k
  have h3 : 3 ≤ q := three_le_of_odd hq hq_odd
  have hdvd : (X ^ ((q ^ 2 + 1) / 2) - X : k[X]) ∣ (X ^ (q ^ 2) - X : k[X]) :=
    X_pow_half_sq_succ_sub_X_dvd (by omega) hq_odd
  have ⟨hspl, hnodup⟩ := splits_and_nodup_of_dvd_card_sub hq hdvd
  have hgt : 1 < (q ^ 2 + 1) / 2 := by
    have : 9 ≤ q ^ 2 := by nlinarith
    omega
  have hne : (X ^ ((q ^ 2 + 1) / 2) - X : k[X]) ≠ 0 := fun h ↦ by
    have hc := congrArg (fun p : k[X] ↦ p.coeff 1) h
    simp [coeff_X_pow, hgt.ne] at hc
  have hdeg : (X ^ ((q ^ 2 + 1) / 2) - X : k[X]).natDegree = (q ^ 2 + 1) / 2 := by
    rw [sub_eq_add_neg, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
    rw [degree_neg, degree_X, degree_X_pow]
    exact_mod_cast hgt
  have hroots : ((X ^ ((q ^ 2 + 1) / 2) - X : k[X]).roots.toFinset : Finset k) =
      Finset.univ.filter (fun a : k ↦ a ^ ((q ^ 2 + 1) / 2) = a) := by
    ext a
    simp [mem_roots hne, sub_eq_zero]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← hroots,
    Multiset.toFinset_card_of_nodup hnodup, splits_iff_card_roots.mp hspl, hdeg]

/-- Exact affine point count: `Nat.card (AffinePoint k q) = (q ^ 3 + q) / 2`. -/
theorem natCard_affinePoint_eq (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) :
    Nat.card (AffinePoint k q) = (q ^ 3 + q) / 2 := by
  have hbase (a : {a : k // a ^ ((q ^ 2 + 1) / 2) = a}) :
      ∃ b : k, b ^ q + b = a.1 ^ ((q + 1) / 2) :=
    (exists_affinePoint_snd_iff k q hq hq_odd).mpr a.2
  let b₀ : {a : k // a ^ ((q ^ 2 + 1) / 2) = a} → k := fun a ↦ (hbase a).choose
  have hb₀ (a : {a : k // a ^ ((q ^ 2 + 1) / 2) = a}) :
      (b₀ a) ^ q + b₀ a = a.1 ^ ((q + 1) / 2) := (hbase a).choose_spec
  let e : AffinePoint k q ≃
      {a : k // a ^ ((q ^ 2 + 1) / 2) = a} × traceZeroSubgroup k q hq :=
    { toFun := fun pt ↦
        let a' : {a : k // a ^ ((q ^ 2 + 1) / 2) = a} :=
          ⟨pt.1.1, (exists_affinePoint_snd_iff k q hq hq_odd).mp ⟨pt.1.2, pt.2⟩⟩
        ⟨a', ⟨pt.1.2 - b₀ a', by
          rw [mem_traceZeroSubgroup_iff, ← fqAddTraceHom_apply hq, map_sub,
            fqAddTraceHom_apply, fqAddTraceHom_apply, pt.2, hb₀ a', sub_self]⟩⟩
      invFun := fun ⟨a', c⟩ ↦
        ⟨(a'.1, b₀ a' + c.1), by
          rw [← fqAddTraceHom_apply hq, map_add, fqAddTraceHom_apply, fqAddTraceHom_apply,
            (mem_traceZeroSubgroup_iff hq).mp c.2, add_zero, hb₀ a']⟩
      left_inv := fun pt ↦ Subtype.ext <| Prod.ext rfl (by simp)
      right_inv := fun ⟨a', c⟩ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext (by simp)) }
  rw [Nat.card_congr e, Nat.card_prod, natCard_affineBase_eq k q hq hq_odd,
    natCard_traceZeroSubgroup k q hq hq_odd]
  have heven : 2 ∣ q ^ 2 + 1 := Even.two_dvd (hq_odd.pow.add_odd odd_one)
  rw [Nat.div_mul_right_comm heven, show (q ^ 2 + 1) * q = q ^ 3 + q by ring]

end AffineCounting

/-! ### 2. Classification of finite degree-`1` places via Kummer lifting -/

section PlaceClassification

private lemma monic_equationPolynomial {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) :
    (equationPolynomial k q).Monic := by
  have h3 : 3 ≤ q := three_le_of_odd hq hq_odd
  rw [equationPolynomial_def, add_sub_assoc]
  refine monic_X_pow_add ?_
  exact (degree_X_sub_C_le _).trans_lt (by exact_mod_cast (by omega : 1 < q))

private lemma minpoly_genY {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    minpoly (RatFunc k) (genY k q) = equationPolynomial k q := by
  have h0 : aeval (genY k q) (equationPolynomial k q) = 0 := by
    rw [genY_def, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  exact (minpoly.eq_of_irreducible_of_monic Fact.out h0
    (monic_equationPolynomial hq hq_odd)).symm

/-- Map a non-infinite degree-`1` place `P` of `FunctionField k q` to its affine coordinates
`(x(P), y(P)) ∈ AffinePoint k q`. -/
def placeToAffine (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))]
    (P : {P : Place k (FunctionField k q) // P.degree = 1 ∧ P ≠ inftyPlace k q hq hq_odd}) :
    AffinePoint k q :=
  let hX : genX k q ∈ P.1.integers := genX_mem_integers_of_ne_inftyPlace k q hq hq_odd P.2.2
  let hY : genY k q ∈ P.1.integers := genY_mem_integers_of_ne_inftyPlace k q hq hq_odd P.2.2
  ⟨(P.1.evalAtRational P.2.1 ⟨genX k q, hX⟩, P.1.evalAtRational P.2.1 ⟨genY k q, hY⟩), by
    have heq : (⟨genY k q, hY⟩ : P.1.integers) ^ q + ⟨genY k q, hY⟩ =
        ⟨genX k q, hX⟩ ^ ((q + 1) / 2) := Subtype.ext (genY_pow_add_genY k q)
    have h := congrArg (P.1.evalAtRational P.2.1) heq
    simpa only [map_add, map_pow] using h⟩

private lemma placeToAffine_fst {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))]
    (P : {P : Place k (FunctionField k q) // P.degree = 1 ∧ P ≠ inftyPlace k q hq hq_odd}) :
    (placeToAffine k q hq hq_odd P).1.1 =
      P.1.evalAtRational P.2.1 ⟨genX k q, genX_mem_integers_of_ne_inftyPlace k q hq hq_odd P.2.2⟩ :=
  rfl

private lemma placeToAffine_snd {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))]
    (P : {P : Place k (FunctionField k q) // P.degree = 1 ∧ P ≠ inftyPlace k q hq hq_odd}) :
    (placeToAffine k q hq hq_odd P).1.2 =
      P.1.evalAtRational P.2.1 ⟨genY k q, genY_mem_integers_of_ne_inftyPlace k q hq hq_odd P.2.2⟩ :=
  rfl

private lemma restrict_eq_adic_of_evalAtRational_genX {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))]
    {P : Place k (FunctionField k q)} (hP : P.degree = 1)
    (hPne : P ≠ inftyPlace k q hq hq_odd) {a : k}
    (ha : P.evalAtRational hP ⟨genX k q, genX_mem_integers_of_ne_inftyPlace k q hq hq_odd hPne⟩ =
      a) :
    P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C a) := by
  have hval : P.valuation (genX k q - algebraMap k (FunctionField k q) a) < 1 := by
    rw [← ha]
    exact P.valuation_sub_evalAtRational_lt_one hP
      ⟨genX k q, genX_mem_integers_of_ne_inftyPlace k q hq hq_odd hPne⟩
  have heq : genX k q - algebraMap k (FunctionField k q) a =
      algebraMap (RatFunc k) (FunctionField k q) (RatFunc.X - RatFunc.C a) := by
    rw [genX_def, IsScalarTower.algebraMap_apply k (RatFunc k) (FunctionField k q),
      RatFunc.algebraMap_eq_C, ← map_sub]
  rw [heq, Place.valuation_algebraMap_restrict k (RatFunc k) P (RatFunc.X - RatFunc.C a)] at hval
  have hres_lt : (P.restrict k (RatFunc k)).valuation (RatFunc.X - RatFunc.C a) < 1 := by
    by_contra hle
    rw [not_lt] at hle
    have h1 := one_le_pow₀ (n := Place.ramificationIdx (RatFunc k) P) hle
    exact not_lt_of_ge h1 hval
  have hne : (RatFunc.X - RatFunc.C a : RatFunc k) ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero a)
  have hpos : 0 < (P.restrict k (RatFunc k)).ord (RatFunc.X - RatFunc.C a) :=
    (Place.valuation_lt_one_iff_ord_pos _ hne).mp hres_lt
  exact Place.ord_X_sub_C_pos_iff.mp hpos

private lemma evalAtRational_genX_of_restrict_eq {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))]
    {P : Place k (FunctionField k q)} (hP : P.degree = 1) {a : k}
    (hres : P.restrict k (RatFunc k) = Place.adicOfIrreducible (irreducible_X_sub_C a)) :
    ∃ hPne : P ≠ inftyPlace k q hq hq_odd,
      P.evalAtRational hP ⟨genX k q, genX_mem_integers_of_ne_inftyPlace k q hq hq_odd hPne⟩ =
        a := by
  have hPne : P ≠ inftyPlace k q hq hq_odd := fun h ↦ by
    rw [h, restrict_inftyPlace] at hres
    exact Place.adicOfIrreducible_ne_infty (irreducible_X_sub_C a) hres.symm
  refine ⟨hPne, ?_⟩
  rw [Place.evalAtRational_eq_iff_valuation_sub_lt_one]
  have heq : (genX k q : FunctionField k q) - algebraMap k (FunctionField k q) a =
      algebraMap (RatFunc k) (FunctionField k q) (RatFunc.X - RatFunc.C a) := by
    rw [genX_def, IsScalarTower.algebraMap_apply k (RatFunc k) (FunctionField k q),
      RatFunc.algebraMap_eq_C, ← map_sub]
  rw [heq, Place.valuation_algebraMap_restrict k (RatFunc k) P (RatFunc.X - RatFunc.C a), hres]
  have hord : (Place.adicOfIrreducible (irreducible_X_sub_C a)).ord (RatFunc.X - RatFunc.C a) = 1 :=
    Place.ord_adicOfIrreducible_X_sub_C_self a
  have hne : (RatFunc.X - RatFunc.C a : RatFunc k) ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero a)
  have hvlt : (Place.adicOfIrreducible (irreducible_X_sub_C a)).valuation
      (RatFunc.X - RatFunc.C a) < 1 :=
    (Place.valuation_lt_one_iff_ord_pos _ hne).mpr (by omega)
  exact pow_lt_one₀ (by simp) hvlt (Place.ramificationIdx_pos (RatFunc k) P).ne'

private lemma kummer_fibre_at_base {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))]
    {a : k} (ha : a ^ ((q ^ 2 + 1) / 2) = a) :
    let Pa := Place.adicOfIrreducible (irreducible_X_sub_C a)
    (∀ P : Place k (FunctionField k q), P.restrict k (RatFunc k) = Pa →
      Place.ramificationIdx (RatFunc k) P = 1 ∧
        Place.relativeDegree k (RatFunc k) P = 1 ∧
        P.degree = 1 ∧ P ≠ inftyPlace k q hq hq_odd) ∧
    (∀ b : k, b ^ q + b = a ^ ((q + 1) / 2) →
      ∃! P : Place k (FunctionField k q), P.restrict k (RatFunc k) = Pa ∧
        ∃ hP : P.degree = 1, ∃ hPne : P ≠ inftyPlace k q hq hq_odd,
          P.evalAtRational hP ⟨genY k q, genY_mem_integers_of_ne_inftyPlace k q hq hq_odd hPne⟩ =
            b) := by
  classical
  have h3 : 3 ≤ q := three_le_of_odd hq hq_odd
  let Pa := Place.adicOfIrreducible (irreducible_X_sub_C a)
  let xPa : Pa.integers := ⟨RatFunc.X, Place.X_mem_integers_adicOfIrreducible _⟩
  let φ : Pa.integers[X] := X ^ q + X - C (xPa ^ ((q + 1) / 2))
  have hφ_map : φ.map (algebraMap Pa.integers (RatFunc k)) = minpoly (RatFunc k) (genY k q) := by
    rw [minpoly_genY hq hq_odd, equationPolynomial_def]
    simp only [φ, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    rw [ValuationSubring.algebraMap_apply, SubmonoidClass.coe_pow]
  have hφ_deg : φ.natDegree = q := by
    rw [show φ = X ^ q + (X - C (xPa ^ ((q + 1) / 2))) by ring,
      natDegree_add_eq_left_of_degree_lt]
    · exact natDegree_X_pow q
    · rw [degree_X_pow]
      exact (degree_X_sub_C_le _).trans_lt (by exact_mod_cast (by omega : 1 < q))
  have hres_x : IsLocalRing.residue Pa.integers xPa = algebraMap k Pa.ResidueField a :=
    Place.residue_X_adicOfIrreducible_X_sub_C a
  have hφ_res : φ.map (IsLocalRing.residue Pa.integers) =
      (X ^ q + X - C (a ^ ((q + 1) / 2) : k)).map (algebraMap k Pa.ResidueField) := by
    simp only [φ, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C, map_pow, hres_x]
  obtain ⟨b₀, hb₀⟩ := (exists_affinePoint_snd_iff k q hq hq_odd).mpr ha
  have hpoly_fac : (X ^ q + X - C (a ^ ((q + 1) / 2) : k) : k[X]) =
      ∏ c : traceZeroSubgroup k q hq, (X - C (b₀ + c.1)) := by
    have hcomp1 : (X ^ q + X : k[X]).comp (X - C b₀) = X ^ q + X - C (a ^ ((q + 1) / 2) : k) := by
      rw [add_comp, pow_comp, X_comp, poly_sub_pow_q hq hq_odd b₀, ← hb₀, C_add]
      ring
    have hadd_poly : (X ^ q + X : k[X]) =
        ∏ c : traceZeroSubgroup k q hq, (X - C c.1) := by
      rw [← additivePolynomial_traceZeroSubgroup k q hq hq_odd,
        AddSubgroup.additivePolynomial_eq_prod]
    rw [← hcomp1, hadd_poly, prod_comp]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    rw [sub_comp, X_comp, C_comp, C_add]
    ring
  let γ : traceZeroSubgroup k q hq → Pa.ResidueField[X] :=
    fun c ↦ X - C (algebraMap k Pa.ResidueField (b₀ + c.1))
  have hγ_monic : ∀ c, (γ c).Monic := fun c ↦ monic_X_sub_C _
  have hγ_irr : ∀ c, Irreducible (γ c) := fun c ↦ irreducible_X_sub_C _
  have hγ_inj : Function.Injective γ := fun c₁ c₂ h ↦ by
    have hC := sub_right_inj.mp h
    have hmap := C_injective hC
    have hk := (algebraMap k Pa.ResidueField).injective hmap
    exact Subtype.ext (add_left_cancel hk)
  have hγ_prod : ∏ c, γ c = φ.map (IsLocalRing.residue Pa.integers) := by
    rw [hφ_res, hpoly_fac, Polynomial.map_prod]
    refine Finset.prod_congr rfl fun c _ ↦ ?_
    simp [γ]
  have hgenY_top : (RatFunc k)⟮genY k q⟯ = ⊤ := by
    rw [genY_def]
    exact IntermediateField.adjoin_root_eq_top _
  have hPart1 : ∀ P : Place k (FunctionField k q), P.restrict k (RatFunc k) = Pa →
      Place.ramificationIdx (RatFunc k) P = 1 ∧
        Place.relativeDegree k (RatFunc k) P = 1 ∧
        P.degree = 1 ∧ P ≠ inftyPlace k q hq hq_odd := by
    intro P hres
    have hram : Place.ramificationIdx (RatFunc k) P = 1 :=
      Place.ramificationIdx_eq_one_of_prod_eq_map_residue (IsFunctionField.ratFunc k) Pa
        hgenY_top hφ_map hγ_monic hγ_irr hγ_inj hγ_prod hres
    obtain ⟨e, he⟩ := Place.exists_equiv_restrict_eq_of_prod_eq_map_residue
      (k' := k) (F' := FunctionField k q) (IsFunctionField.ratFunc k) Pa
      hgenY_top hφ_map hγ_monic hγ_irr hγ_inj hγ_prod
    have hrel : Place.relativeDegree k (RatFunc k) P = 1 := by
      have h := he (e.symm ⟨P, hres⟩)
      rw [Equiv.apply_symm_apply] at h
      dsimp only [γ] at h
      rwa [natDegree_X_sub_C] at h
    have hdeg : P.degree = 1 := by
      rw [Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k), hres, hrel,
        Place.degree_adicOfIrreducible_X_sub_C, mul_one]
    have hne : P ≠ inftyPlace k q hq hq_odd := fun h ↦ by
      rw [h, restrict_inftyPlace] at hres
      exact Place.adicOfIrreducible_ne_infty (irreducible_X_sub_C a) hres.symm
    exact ⟨hram, hrel, hdeg, hne⟩
  have hsep : (φ.map (IsLocalRing.residue Pa.integers)).Separable := by
    have hq0 : (q : Pa.ResidueField) = 0 := by
      rw [← map_natCast (algebraMap k Pa.ResidueField) q, natCast_eq_zero_of_sq hq, map_zero]
    rw [hφ_res, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X,
      Polynomial.map_C]
    change IsCoprime _ (derivative _)
    have hder : derivative (X ^ q + X - C ((algebraMap k Pa.ResidueField) (a ^ ((q + 1) / 2))) :
        Pa.ResidueField[X]) = 1 := by
      rw [derivative_sub, derivative_add, derivative_X_pow, derivative_X, derivative_C, sub_zero]
      simp [hq0]
    rw [hder]
    exact isCoprime_one_right
  have hsplit : (φ.map (IsLocalRing.residue Pa.integers)).Splits := by
    rw [← hγ_prod]
    exact Splits.prod fun c _ ↦ Splits.X_sub_C _
  obtain ⟨s, hscard, hsP⟩ :=
    Place.exists_finset_card_eq_forall_exists_restrict_eq_valuation_sub_lt_one
      (k' := k) (F' := FunctionField k q) (IsFunctionField.ratFunc k) Pa
      (Place.degree_adicOfIrreducible_X_sub_C a) (genY k q) hφ_map hsep hsplit
  rw [hφ_deg] at hscard
  let P_of : ∀ b ∈ s, Place k (FunctionField k q) := fun b hb ↦ (hsP b hb).choose
  have hP_of_res : ∀ b (hb : b ∈ s), (P_of b hb).restrict k (RatFunc k) = Pa :=
    fun b hb ↦ (hsP b hb).choose_spec.1
  have hP_of_val : ∀ b (hb : b ∈ s),
      (P_of b hb).valuation (genY k q - algebraMap k (FunctionField k q) b) < 1 :=
    fun b hb ↦ (hsP b hb).choose_spec.2
  have hP_of_evalY : ∀ b (hb : b ∈ s),
      (P_of b hb).evalAtRational (hPart1 (P_of b hb) (hP_of_res b hb)).2.2.1
        ⟨genY k q, genY_mem_integers_of_ne_inftyPlace k q hq hq_odd
          (hPart1 (P_of b hb) (hP_of_res b hb)).2.2.2⟩ = b := by
    intro b hb
    exact ((P_of b hb).evalAtRational_eq_iff_valuation_sub_lt_one _ _ b).mpr (hP_of_val b hb)
  have hP_of_eq : ∀ b (hb : b ∈ s), b ^ q + b = a ^ ((q + 1) / 2) := by
    intro b hb
    let Psub : {P : Place k (FunctionField k q) //
        P.degree = 1 ∧ P ≠ inftyPlace k q hq hq_odd} :=
      ⟨P_of b hb, (hPart1 (P_of b hb) (hP_of_res b hb)).2.2.1,
        (hPart1 (P_of b hb) (hP_of_res b hb)).2.2.2⟩
    have hx : (placeToAffine k q hq hq_odd Psub).1.1 = a :=
      (evalAtRational_genX_of_restrict_eq hq hq_odd Psub.2.1 (hP_of_res b hb)).2
    have hy : (placeToAffine k q hq hq_odd Psub).1.2 = b := hP_of_evalY b hb
    have heq := (placeToAffine k q hq hq_odd Psub).2
    rwa [hx, hy] at heq
  let _ := Fintype.ofFinite k
  let S_a : Finset k := Finset.univ.filter (fun b : k ↦ b ^ q + b = a ^ ((q + 1) / 2))
  have hs_sub : s ⊆ S_a := fun b hb ↦ by
    rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ b, hP_of_eq b hb⟩
  have hSa_card : S_a.card = q := by
    let eSa : traceZeroSubgroup k q hq ≃ S_a :=
      { toFun := fun c ↦ ⟨b₀ + c.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
          rw [← fqAddTraceHom_apply hq, map_add, fqAddTraceHom_apply, fqAddTraceHom_apply,
            (mem_traceZeroSubgroup_iff hq).mp c.2, add_zero, hb₀]⟩⟩
        invFun := fun b ↦ ⟨b.1 - b₀, by
          rw [mem_traceZeroSubgroup_iff, ← fqAddTraceHom_apply hq, map_sub,
            fqAddTraceHom_apply, fqAddTraceHom_apply, (Finset.mem_filter.mp b.2).2, hb₀,
            sub_self]⟩
        left_inv := fun c ↦ Subtype.ext (by simp)
        right_inv := fun b ↦ Subtype.ext (by simp) }
    rw [← Fintype.card_coe S_a, Fintype.card_congr eSa.symm, ← Nat.card_eq_fintype_card,
      natCard_traceZeroSubgroup k q hq hq_odd]
  have hs_eq : s = S_a := Finset.eq_of_subset_of_card_le hs_sub (by rw [hSa_card, hscard])
  let im : Finset (Place k (FunctionField k q)) := s.attach.image fun x ↦ P_of x.1 x.2
  have him_inj : Function.Injective (fun x : s ↦ P_of x.1 x.2) := fun x y h ↦ by
    change P_of x.1 x.2 = P_of y.1 y.2 at h
    have hx1 := hP_of_val x.1 x.2
    rw [h] at hx1
    exact Subtype.ext ((P_of y.1 y.2).eq_of_valuation_sub_lt_one hx1 (hP_of_val y.1 y.2))
  have him_card : im.card = q := by
    rw [Finset.card_image_of_injective _ him_inj, Finset.card_attach, hscard]
  have him_sub : (im : Set (Place k (FunctionField k q))) ⊆
      {P : Place k (FunctionField k q) | P.restrict k (RatFunc k) = Pa} := by
    intro P hP
    rw [Finset.mem_coe, Finset.mem_image] at hP
    obtain ⟨x, -, rfl⟩ := hP
    exact hP_of_res x.1 x.2
  have hncard_le : {P : Place k (FunctionField k q) | P.restrict k (RatFunc k) = Pa}.ncard ≤ q :=
    (Place.ncard_setOf_restrict_eq_le_finrank k (RatFunc k) Pa).trans_eq
      (finrank_eq k q hq hq_odd)
  have him_eq : (im : Set (Place k (FunctionField k q))) =
      {P : Place k (FunctionField k q) | P.restrict k (RatFunc k) = Pa} :=
    Set.eq_of_subset_of_ncard_le him_sub (by rw [Set.ncard_coe_finset, him_card]; exact hncard_le)
      (Place.finite_setOf_restrict_eq k (RatFunc k) Pa)
  refine ⟨hPart1, fun b hb ↦ ?_⟩
  have hbs : b ∈ s := by
    rw [hs_eq, Finset.mem_filter]
    exact ⟨Finset.mem_univ b, hb⟩
  refine ⟨P_of b hbs, ⟨hP_of_res b hbs, (hPart1 _ (hP_of_res b hbs)).2.2.1,
    (hPart1 _ (hP_of_res b hbs)).2.2.2, hP_of_evalY b hbs⟩, ?_⟩
  rintro P ⟨hPres, hPdeg, hPne, hPy⟩
  have hPim : P ∈ im := by
    rw [← Finset.mem_coe, him_eq]
    exact hPres
  rw [Finset.mem_image] at hPim
  obtain ⟨⟨b', hb'⟩, -, rfl⟩ := hPim
  have hb'_eq : b' = b := by
    have h1 := hP_of_evalY b' hb'
    simpa only [hPy] using h1.symm
  subst hb'_eq
  rfl

private lemma existsUnique_place_of_affinePoint {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] (pt : AffinePoint k q) :
    ∃! P : Place k (FunctionField k q),
      ∃ hP : P.degree = 1, ∃ hPne : P ≠ inftyPlace k q hq hq_odd,
        P.evalAtRational hP
            ⟨genX k q, genX_mem_integers_of_ne_inftyPlace k q hq hq_odd hPne⟩ = pt.1.1 ∧
          P.evalAtRational hP
            ⟨genY k q, genY_mem_integers_of_ne_inftyPlace k q hq hq_odd hPne⟩ = pt.1.2 := by
  have ha : pt.1.1 ^ ((q ^ 2 + 1) / 2) = pt.1.1 :=
    (exists_affinePoint_snd_iff k q hq hq_odd).mp ⟨pt.1.2, pt.2⟩
  obtain ⟨-, hPart2⟩ := kummer_fibre_at_base hq hq_odd ha
  obtain ⟨P, ⟨hPres, hPdeg, hPne, hPy⟩, huniq⟩ := hPart2 pt.1.2 pt.2
  have hPx := (evalAtRational_genX_of_restrict_eq hq hq_odd hPdeg hPres).2
  refine ⟨P, ⟨hPdeg, hPne, hPx, hPy⟩, ?_⟩
  rintro P' ⟨hP'deg, hP'ne, hP'x, hP'y⟩
  have hP'res := restrict_eq_adic_of_evalAtRational_genX hq hq_odd hP'deg hP'ne hP'x
  exact huniq P' ⟨hP'res, hP'deg, hP'ne, hP'y⟩

/-- The unique degree-`1` place of `FunctionField k q` corresponding to an affine point
`(a, b) ∈ AffinePoint k q`. -/
def affinePlace (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] (pt : AffinePoint k q) :
    Place k (FunctionField k q) :=
  (existsUnique_place_of_affinePoint hq hq_odd pt).choose

/-- `affinePlace` always has degree `1`. -/
@[simp]
theorem degree_affinePlace (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] (pt : AffinePoint k q) :
    (affinePlace k q hq hq_odd pt).degree = 1 :=
  (existsUnique_place_of_affinePoint hq hq_odd pt).choose_spec.1.choose

/-- `affinePlace` is never equal to `inftyPlace`. -/
theorem affinePlace_ne_inftyPlace (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] (pt : AffinePoint k q) :
    affinePlace k q hq hq_odd pt ≠ inftyPlace k q hq hq_odd :=
  (existsUnique_place_of_affinePoint hq hq_odd pt).choose_spec.1.choose_spec.choose

/-- Evaluating `genX` at `affinePlace` yields the first coordinate `a`. -/
theorem evalAtRational_genX_affinePlace (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] (pt : AffinePoint k q) :
    (affinePlace k q hq hq_odd pt).evalAtRational (degree_affinePlace k q hq hq_odd pt)
        ⟨genX k q, genX_mem_integers_of_ne_inftyPlace k q hq hq_odd
          (affinePlace_ne_inftyPlace k q hq hq_odd pt)⟩ = pt.1.1 :=
  (existsUnique_place_of_affinePoint hq hq_odd pt).choose_spec.1.choose_spec.choose_spec.1

/-- Evaluating `genY` at `affinePlace` yields the second coordinate `b`. -/
theorem evalAtRational_genY_affinePlace (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] (pt : AffinePoint k q) :
    (affinePlace k q hq hq_odd pt).evalAtRational (degree_affinePlace k q hq hq_odd pt)
        ⟨genY k q, genY_mem_integers_of_ne_inftyPlace k q hq hq_odd
          (affinePlace_ne_inftyPlace k q hq hq_odd pt)⟩ = pt.1.2 :=
  (existsUnique_place_of_affinePoint hq hq_odd pt).choose_spec.1.choose_spec.choose_spec.2

/-- `affinePlace` restricts to `P_{X - a}` over `k(x)`. -/
@[simp]
theorem restrict_affinePlace (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] (pt : AffinePoint k q) :
    (affinePlace k q hq hq_odd pt).restrict k (RatFunc k) =
      Place.adicOfIrreducible (irreducible_X_sub_C pt.1.1) :=
  restrict_eq_adic_of_evalAtRational_genX hq hq_odd (degree_affinePlace k q hq hq_odd pt)
    (affinePlace_ne_inftyPlace k q hq hq_odd pt) (evalAtRational_genX_affinePlace k q hq hq_odd pt)

/-- Every `affinePlace` is unramified over `k(x)`. -/
theorem ramificationIdx_affinePlace (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] (pt : AffinePoint k q) :
    Place.ramificationIdx (RatFunc k) (affinePlace k q hq hq_odd pt) = 1 := by
  have ha : pt.1.1 ^ ((q ^ 2 + 1) / 2) = pt.1.1 :=
    (exists_affinePoint_snd_iff k q hq hq_odd).mp ⟨pt.1.2, pt.2⟩
  exact ((kummer_fibre_at_base hq hq_odd ha).1 _ (restrict_affinePlace k q hq hq_odd pt)).1

/-- `affinePlace` is injective. -/
theorem affinePlace_injective (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    Function.Injective (affinePlace k q hq hq_odd) := by
  intro pt₁ pt₂ h
  have hvx1 : (affinePlace k q hq hq_odd pt₁).valuation
      (genX k q - algebraMap k (FunctionField k q) pt₁.1.1) < 1 := by
    rw [← evalAtRational_genX_affinePlace k q hq hq_odd pt₁]
    exact Place.valuation_sub_evalAtRational_lt_one _ _
  have hvx2 : (affinePlace k q hq hq_odd pt₂).valuation
      (genX k q - algebraMap k (FunctionField k q) pt₂.1.1) < 1 := by
    rw [← evalAtRational_genX_affinePlace k q hq hq_odd pt₂]
    exact Place.valuation_sub_evalAtRational_lt_one _ _
  rw [h] at hvx1
  have hvy1 : (affinePlace k q hq hq_odd pt₁).valuation
      (genY k q - algebraMap k (FunctionField k q) pt₁.1.2) < 1 := by
    rw [← evalAtRational_genY_affinePlace k q hq hq_odd pt₁]
    exact Place.valuation_sub_evalAtRational_lt_one _ _
  have hvy2 : (affinePlace k q hq hq_odd pt₂).valuation
      (genY k q - algebraMap k (FunctionField k q) pt₂.1.2) < 1 := by
    rw [← evalAtRational_genY_affinePlace k q hq hq_odd pt₂]
    exact Place.valuation_sub_evalAtRational_lt_one _ _
  rw [h] at hvy1
  exact Subtype.ext (Prod.ext
    ((affinePlace k q hq hq_odd pt₂).eq_of_valuation_sub_lt_one hvx1 hvx2)
    ((affinePlace k q hq hq_odd pt₂).eq_of_valuation_sub_lt_one hvy1 hvy2))

/-- Bijection between `AffinePoint k q` and non-infinite degree-`1` places of `FunctionField k q`.
-/
def affinePointEquiv (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    AffinePoint k q ≃
      {P : Place k (FunctionField k q) // P.degree = 1 ∧ P ≠ inftyPlace k q hq hq_odd} where
  toFun pt := ⟨affinePlace k q hq hq_odd pt, degree_affinePlace k q hq hq_odd pt,
    affinePlace_ne_inftyPlace k q hq hq_odd pt⟩
  invFun P := placeToAffine k q hq hq_odd P
  left_inv pt := by
    apply Subtype.ext
    ext
    · exact evalAtRational_genX_affinePlace k q hq hq_odd pt
    · exact evalAtRational_genY_affinePlace k q hq hq_odd pt
  right_inv P := by
    apply Subtype.ext
    symm
    exact (existsUnique_place_of_affinePoint hq hq_odd
      (placeToAffine k q hq hq_odd P)).choose_spec.2 P.1 ⟨P.2.1, P.2.2, rfl, rfl⟩

/-- Bijection between `Option (AffinePoint k q)` and all degree-`1` places of `FunctionField k q`,
sending `none ↦ P_∞` and `some pt ↦ affinePlace pt`. -/
def degreeOnePlaceEquiv (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    Option (AffinePoint k q) ≃ {P : Place k (FunctionField k q) // P.degree = 1} where
  toFun
    | none => ⟨inftyPlace k q hq hq_odd, degree_inftyPlace k q hq hq_odd⟩
    | some pt => ⟨affinePlace k q hq hq_odd pt, degree_affinePlace k q hq hq_odd pt⟩
  invFun P := by
    classical
    exact if h : P.1 = inftyPlace k q hq hq_odd then none else
      some (placeToAffine k q hq hq_odd ⟨P.1, P.2, h⟩)
  left_inv
    | none => by simp
    | some pt => by
      have hne : affinePlace k q hq hq_odd pt ≠ inftyPlace k q hq hq_odd :=
        affinePlace_ne_inftyPlace k q hq hq_odd pt
      simp only [hne, ↓reduceDIte]
      congr 1
      exact (affinePointEquiv k q hq hq_odd).left_inv pt
  right_inv P := by
    by_cases h : P.1 = inftyPlace k q hq hq_odd
    · simp only [h, ↓reduceDIte]
      exact Subtype.ext h.symm
    · simp only [h, ↓reduceDIte]
      exact Subtype.ext <| congrArg (fun X :
          {Q : Place k (FunctionField k q) // Q.degree = 1 ∧ Q ≠ inftyPlace k q hq hq_odd} ↦ X.1)
        ((affinePointEquiv k q hq hq_odd).right_inv ⟨P.1, P.2, h⟩)

/-- Every degree-`1` place of `FunctionField k q` is either `inftyPlace` or `affinePlace pt`. -/
theorem eq_inftyPlace_or_exists_affinePlace (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))]
    {P : Place k (FunctionField k q)} (hP : P.degree = 1) :
    P = inftyPlace k q hq hq_odd ∨ ∃ pt : AffinePoint k q, P = affinePlace k q hq hq_odd pt := by
  by_cases h : P = inftyPlace k q hq hq_odd
  · exact Or.inl h
  · right
    refine ⟨placeToAffine k q hq hq_odd ⟨P, hP, h⟩, ?_⟩
    exact congrArg (fun X :
        {Q : Place k (FunctionField k q) // Q.degree = 1 ∧ Q ≠ inftyPlace k q hq hq_odd} ↦ X.1)
      ((affinePointEquiv k q hq hq_odd).right_inv ⟨P, hP, h⟩).symm

end PlaceClassification

/-! ### 3. Point count, Hasse–Weil maximality, and bound discrepancy -/

section PointCounting

/-- Exact count of `k`-rational places: `#𝒳(𝔽_{q^2}) = (q ^ 3 + q + 2) / 2`. -/
theorem natCard_degree_one_places (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    Nat.card {P : Place k (FunctionField k q) // P.degree = 1} = (q ^ 3 + q + 2) / 2 := by
  classical
  have _ : Finite {P : Place k (FunctionField k q) // P.degree = 1} :=
    Finite.of_equiv _ (degreeOnePlaceEquiv k q hq hq_odd)
  let _ := Fintype.ofFinite {P : Place k (FunctionField k q) // P.degree = 1}
  rw [← Nat.card_congr (degreeOnePlaceEquiv k q hq hq_odd), Nat.card_eq_fintype_card,
    Fintype.card_option, ← Nat.card_eq_fintype_card, natCard_affinePoint_eq k q hq hq_odd]
  have heven : 2 ∣ q ^ 3 + q := Even.two_dvd ((hq_odd.pow).add_odd hq_odd)
  omega

/-- The curve `y ^ q + y = x ^ ((q + 1) / 2)` is Hasse–Weil maximal over `𝔽_{q^2}`. -/
theorem isHasseWeilMaximal_curve (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    PaperLib.FunctionField.IsHasseWeilMaximal k (FunctionField k q) := by
  obtain ⟨p, n, hp, hn, _, hqeq⟩ := exists_prime_pow_of_sq hq
  have hsq : Nat.card k = p ^ (2 * n) := by
    rw [hq, hqeq, ← pow_mul, mul_comm n 2]
  rw [isHasseWeilMaximal_iff_of_card_eq_pow_two_mul hsq,
    natCard_degree_one_places k q hq hq_odd, genus_eq k q hq hq_odd, ← hqeq]
  have h1 : q ^ 2 = p ^ (2 * n) := by rw [← hq, hsq]
  rw [← h1]
  obtain ⟨r, rfl⟩ := hq_odd
  have hnum1 : ((2 * r + 1) ^ 3 + (2 * r + 1) + 2) / 2 = 4 * r ^ 3 + 6 * r ^ 2 + 4 * r + 2 := by
    rw [show (2 * r + 1) ^ 3 + (2 * r + 1) + 2 = 2 * (4 * r ^ 3 + 6 * r ^ 2 + 4 * r + 2) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  have hnum2 : (2 * r + 1 - 1) ^ 2 / 4 = r ^ 2 := by
    rw [show 2 * r + 1 - 1 = 2 * r by omega, show (2 * r) ^ 2 = 4 * r ^ 2 by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  rw [hnum1, hnum2]
  ring

/-- Disproof of the stated upper bound `n ≤ 3/2 (q^2 + 1)` in `access.tex:161,173`:
for every odd prime power `q ≥ 3`, `#𝒳(𝔽_{q^2}) = (q^3 + q + 2) / 2 > (3 / 2) * (q^2 + 1)`. -/
theorem not_natCard_rationalPlaces_le_three_halves (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    (3 * (q ^ 2 + 1 : ℚ)) / 2 <
      (Nat.card {P : Place k (FunctionField k q) // P.degree = 1} : ℚ) := by
  rw [natCard_degree_one_places k q hq hq_odd]
  have heven : 2 ∣ q ^ 3 + q + 2 := by
    obtain ⟨r, rfl⟩ := hq_odd
    exact ⟨4 * r ^ 3 + 6 * r ^ 2 + 4 * r + 2, by ring⟩
  have hq3 : 3 ≤ q := three_le_of_odd hq hq_odd
  have hcast : (((q ^ 3 + q + 2) / 2 : ℕ) : ℚ) = ((q : ℚ) ^ 3 + q + 2) / 2 := by
    obtain ⟨m, hm⟩ := heven
    rw [hm, Nat.mul_div_cancel_left _ (by decide)]
    have hmQ : (2 * (m : ℚ)) = (q : ℚ) ^ 3 + q + 2 := by exact_mod_cast hm.symm
    linarith
  rw [hcast]
  have hqQ : (3 : ℚ) ≤ q := by exact_mod_cast hq3
  nlinarith [sq_nonneg (q : ℚ)]

/-- Even for the affine point count `n_aff = (q ^ 3 + q) / 2`, the bound `≤ 3/2 (q^2 + 1)` fails
for every odd `q ≥ 5`. -/
theorem not_natCard_affinePoint_le_three_halves (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) (hq5 : 5 ≤ q) :
    (3 * (q ^ 2 + 1 : ℚ)) / 2 < (Nat.card (AffinePoint k q) : ℚ) := by
  rw [natCard_affinePoint_eq k q hq hq_odd]
  have heven : 2 ∣ q ^ 3 + q := Even.two_dvd ((hq_odd.pow).add_odd hq_odd)
  have hcast : (((q ^ 3 + q) / 2 : ℕ) : ℚ) = ((q : ℚ) ^ 3 + q) / 2 := by
    obtain ⟨m, hm⟩ := heven
    rw [hm, Nat.mul_div_cancel_left _ (by decide)]
    have hmQ : (2 * (m : ℚ)) = (q : ℚ) ^ 3 + q := by exact_mod_cast hm.symm
    linarith
  rw [hcast]
  have hqQ : (5 : ℚ) ≤ q := by exact_mod_cast hq5
  nlinarith [sq_nonneg (q : ℚ)]

end PointCounting

/-! ### 4. Affine evaluation divisor, principal divisor `div(x^((q^2+1)/2) - x)`, and witness -/

section EvaluationDivisor

/-- The canonical evaluation divisor `D = ∑ P`, summed over all `(q ^ 3 + q) / 2` affine
degree-`1` places of `FunctionField k q` (disjoint from `P_∞`). -/
def affineEvalDivisor (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] : Divisor k (FunctionField k q) :=
  Divisor.goppaEvalDivisor (affinePlace k q hq hq_odd)

/-- The degree of `affineEvalDivisor` is `(q ^ 3 + q) / 2`. -/
theorem degree_affineEvalDivisor (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    Divisor.degree (affineEvalDivisor k q hq hq_odd) = (((q ^ 3 + q) / 2 : ℕ) : ℤ) := by
  rw [affineEvalDivisor, Divisor.degree_goppaEvalDivisor (degree_affinePlace k q hq hq_odd),
    ← Nat.card_eq_fintype_card, natCard_affinePoint_eq k q hq hq_odd]

/-- `affineEvalDivisor` is disjoint from `inftyPlace`. -/
@[simp]
theorem coeff_affineEvalDivisor_inftyPlace (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    (affineEvalDivisor k q hq hq_odd).coeff (inftyPlace k q hq hq_odd) = 0 := by
  rw [affineEvalDivisor]
  exact Divisor.coeff_goppaEvalDivisor_of_forall_ne
    (fun pt h ↦ affinePlace_ne_inftyPlace k q hq hq_odd pt h.symm)

/-- Each affine degree-`1` place appears with multiplicity `1` in `affineEvalDivisor`. -/
@[simp]
theorem coeff_affineEvalDivisor_affinePlace (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] (pt : AffinePoint k q) :
    (affineEvalDivisor k q hq hq_odd).coeff (affinePlace k q hq hq_odd pt) = 1 := by
  rw [affineEvalDivisor]
  exact Divisor.coeff_goppaEvalDivisor_apply (affinePlace_injective k q hq hq_odd) pt

/-- `genX ^ ((q ^ 2 + 1) / 2) - genX ≠ 0` in `FunctionField k q`. -/
theorem genX_pow_sub_genX_ne_zero (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    genX k q ^ ((q ^ 2 + 1) / 2) - genX k q ≠ 0 := by
  have h3 : 3 ≤ q := three_le_of_odd hq hq_odd
  have hgt : 1 < (q ^ 2 + 1) / 2 := by
    have : 9 ≤ q ^ 2 := by nlinarith
    omega
  intro h
  have h1 : (inftyPlace k q hq hq_odd).ord (genX k q ^ ((q ^ 2 + 1) / 2)) =
      (((q ^ 2 + 1) / 2 : ℕ) : ℤ) * (-(q : ℤ)) := by
    rw [Place.ord_pow, ord_inftyPlace_genX]
  have h2 : (inftyPlace k q hq hq_odd).ord (genX k q) = -(q : ℤ) :=
    ord_inftyPlace_genX k q hq hq_odd
  have heq : (inftyPlace k q hq hq_odd).ord (genX k q ^ ((q ^ 2 + 1) / 2)) =
      (inftyPlace k q hq hq_odd).ord (genX k q) := by rw [sub_eq_zero.mp h]
  rw [h1, h2] at heq
  have hq_pos : (0 : ℤ) < q := by omega
  have hgt_z : (1 : ℤ) < (((q ^ 2 + 1) / 2 : ℕ) : ℤ) := by exact_mod_cast hgt
  nlinarith

/-- **Principal divisor of `x ^ ((q ^ 2 + 1) / 2) - x`**:
`div(x ^ ((q ^ 2 + 1) / 2) - x) = D - ((q ^ 3 + q) / 2) • P_∞`. -/
theorem principal_genX_pow_sub_genX (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    Divisor.principal (isFunctionField k q)
        (Units.mk0 (genX k q ^ ((q ^ 2 + 1) / 2) - genX k q)
          (genX_pow_sub_genX_ne_zero k q hq hq_odd)) =
      affineEvalDivisor k q hq hq_odd -
        (((q ^ 3 + q) / 2 : ℕ) : ℤ) • WeilDivisor.ofPoint (inftyPlace k q hq hq_odd) := by
  classical
  let _ := Fintype.ofFinite k
  have h3 : 3 ≤ q := three_le_of_odd hq hq_odd
  have hgt : 1 < (q ^ 2 + 1) / 2 := by
    have : 9 ≤ q ^ 2 := by nlinarith
    omega
  let pS : k[X] := X ^ ((q ^ 2 + 1) / 2) - X
  have hpS_ne : pS ≠ 0 := fun h ↦ by
    have hc := congrArg (fun p : k[X] ↦ p.coeff 1) h
    simp [pS, coeff_X_pow, hgt.ne] at hc
  have hpS_monic : pS.Monic := by
    refine monic_X_pow_sub ?_
    rw [degree_X]
    exact_mod_cast hgt
  have ⟨hspl, hnodup⟩ := splits_and_nodup_of_dvd_card_sub hq
    (X_pow_half_sq_succ_sub_X_dvd (by omega) hq_odd)
  let B : Finset k := Finset.univ.filter (fun a : k ↦ a ^ ((q ^ 2 + 1) / 2) = a)
  have hroots : pS.roots.toFinset = B := by
    ext a
    simp [pS, B, mem_roots hpS_ne, sub_eq_zero]
  have hpS_prod : pS = ∏ a ∈ B, (X - C a) := by
    rw [← hroots, Finset.prod_eq_multiset_prod, Multiset.toFinset_val,
      Multiset.dedup_eq_self.mpr hnodup]
    exact (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hpS_monic
      (splits_iff_card_roots.mp hspl)).symm
  have hB_card : B.card = (q ^ 2 + 1) / 2 := by
    simpa [B, Nat.card_eq_fintype_card, Fintype.card_subtype] using
      natCard_affineBase_eq k q hq hq_odd
  let f₀ : RatFunc k := algebraMap k[X] (RatFunc k) pS
  have hf₀_ne : f₀ ≠ 0 := RatFunc.algebraMap_ne_zero hpS_ne
  have hf₀_prod : f₀ = ∏ a ∈ B, algebraMap k[X] (RatFunc k) (X - C a) := by
    dsimp only [f₀]
    rw [hpS_prod, map_prod]
  let u₀ : (RatFunc k)ˣ := Units.mk0 f₀ hf₀_ne
  let linU : k → (RatFunc k)ˣ := fun a ↦
    Units.mk0 (algebraMap k[X] (RatFunc k) (X - C a))
      (RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero a))
  have hu₀ : u₀ = ∏ a ∈ B, linU a := by
    ext
    change f₀ = (Units.coeHom (RatFunc k)) (∏ a ∈ B, linU a)
    rw [map_prod, hf₀_prod]
    rfl
  have hprin_rat : Divisor.principal (IsFunctionField.ratFunc k) u₀ =
      (∑ a ∈ B, WeilDivisor.ofPoint (Place.adicOfIrreducible (irreducible_X_sub_C a))) -
        (((q ^ 2 + 1) / 2 : ℕ) : ℤ) • WeilDivisor.ofPoint (Place.infty k) := by
    have hind : ∀ S : Finset k,
        Divisor.principal (IsFunctionField.ratFunc k) (∏ a ∈ S, linU a) =
          (∑ a ∈ S, WeilDivisor.ofPoint (Place.adicOfIrreducible (irreducible_X_sub_C a))) -
            (S.card : ℤ) • WeilDivisor.ofPoint (Place.infty k) := by
      intro S
      induction S using Finset.induction_on with
      | empty =>
        simp only [Finset.prod_empty, Divisor.principal_one, Finset.sum_empty, Finset.card_empty,
          Nat.cast_zero, zero_smul, sub_zero]
      | @insert a S ha ih =>
        rw [Finset.prod_insert ha, Divisor.principal_mul, ih, Finset.sum_insert ha,
          Finset.card_insert_of_notMem ha]
        have ha_prin : Divisor.principal (IsFunctionField.ratFunc k) (linU a) =
            WeilDivisor.ofPoint (Place.adicOfIrreducible (irreducible_X_sub_C a)) -
              WeilDivisor.ofPoint (Place.infty k) := by
          have hp := Divisor.principal_irreducible (irreducible_X_sub_C a)
          simpa [linU, natDegree_X_sub_C] using hp
        rw [ha_prin]
        push_cast
        rw [add_smul, one_smul]
        abel
    rw [hu₀, hind B, hB_card]
  have hmap_u : Units.map (algebraMap (RatFunc k) (FunctionField k q) :
      RatFunc k →* FunctionField k q) u₀ =
      Units.mk0 (genX k q ^ ((q ^ 2 + 1) / 2) - genX k q)
        (genX_pow_sub_genX_ne_zero k q hq hq_odd) := by
    ext
    change algebraMap (RatFunc k) (FunctionField k q) f₀ =
      genX k q ^ ((q ^ 2 + 1) / 2) - genX k q
    simp only [f₀, pS, map_sub, map_pow, RatFunc.algebraMap_X]
    rw [genX_def]
  have hcon : Divisor.conorm k (FunctionField k q)
      (Divisor.principal (IsFunctionField.ratFunc k) u₀) =
      Divisor.principal (isFunctionField k q)
        (Units.mk0 (genX k q ^ ((q ^ 2 + 1) / 2) - genX k q)
          (genX_pow_sub_genX_ne_zero k q hq hq_odd)) := by
    rw [Divisor.conorm_principal k (FunctionField k q)
      (IsFunctionField.ratFunc k) (isFunctionField k q) u₀, hmap_u]
  rw [← hcon, hprin_rat]
  refine WeilDivisor.ext fun R ↦ ?_
  rw [Divisor.coeff_conorm, WeilDivisor.coeff_sub, WeilDivisor.coeff_sub,
    WeilDivisor.coeff_zsmul, WeilDivisor.coeff_zsmul]
  have hsum_coeff : ∀ Q : Place k (RatFunc k),
      (∑ a ∈ B, WeilDivisor.ofPoint (Place.adicOfIrreducible (irreducible_X_sub_C a))).coeff Q =
        ∑ a ∈ B, (WeilDivisor.ofPoint (Place.adicOfIrreducible (irreducible_X_sub_C a))).coeff Q :=
    fun Q ↦ Finsupp.finsetSum_apply _ _ _
  rw [hsum_coeff]
  rcases eq_or_ne R (inftyPlace k q hq hq_odd) with rfl | hRinf
  · rw [coeff_affineEvalDivisor_inftyPlace, WeilDivisor.coeff_ofPoint_self,
      ramificationIdx_inftyPlace, restrict_inftyPlace]
    have hsum0 : ∑ a ∈ B, (WeilDivisor.ofPoint
        (Place.adicOfIrreducible (irreducible_X_sub_C a))).coeff (Place.infty k) = 0 :=
      Finset.sum_eq_zero fun a _ ↦
        WeilDivisor.coeff_ofPoint_of_ne (Place.adicOfIrreducible_ne_infty _).symm
    rw [hsum0, WeilDivisor.coeff_ofPoint_self, zero_sub, zero_sub, mul_one, mul_neg, mul_one]
    have heven : 2 ∣ q ^ 2 + 1 := Even.two_dvd (hq_odd.pow.add_odd odd_one)
    have hmul : q * ((q ^ 2 + 1) / 2) = (q ^ 3 + q) / 2 := by
      rw [mul_comm, Nat.div_mul_right_comm heven, show (q ^ 2 + 1) * q = q ^ 3 + q by ring]
    have hmul' : -((q * ((q ^ 2 + 1) / 2) : ℕ) : ℤ) = -(((q ^ 3 + q) / 2 : ℕ) : ℤ) := by
      rw [hmul]
    push_cast at hmul'
    exact hmul'
  · have hdeg1_or := eq_inftyPlace_or_exists_affinePlace k q hq hq_odd (P := R)
    by_cases hR : ∃ pt : AffinePoint k q, R = affinePlace k q hq hq_odd pt
    · obtain ⟨pt, rfl⟩ := hR
      rw [coeff_affineEvalDivisor_affinePlace, WeilDivisor.coeff_ofPoint_of_ne hRinf, mul_zero,
        sub_zero, ramificationIdx_affinePlace, restrict_affinePlace, Nat.cast_one, one_mul]
      have hptB : pt.1.1 ∈ B := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (exists_affinePoint_snd_iff k q hq hq_odd).mp ⟨pt.1.2, pt.2⟩⟩
      have hsum1 : ∑ a ∈ B, (WeilDivisor.ofPoint (Place.adicOfIrreducible
          (irreducible_X_sub_C a))).coeff
            (Place.adicOfIrreducible (irreducible_X_sub_C pt.1.1)) = 1 := by
        rw [Finset.sum_eq_single pt.1.1]
        · exact WeilDivisor.coeff_ofPoint_self _
        · intro a _ hane
          exact WeilDivisor.coeff_ofPoint_of_ne
            (Place.adicOfIrreducible_X_sub_C_injective.ne hane.symm)
        · intro h
          exact absurd hptB h
      have hinf0 : (WeilDivisor.ofPoint (Place.infty k)).coeff
          (Place.adicOfIrreducible (irreducible_X_sub_C pt.1.1)) = 0 :=
        WeilDivisor.coeff_ofPoint_of_ne (Place.adicOfIrreducible_ne_infty _)
      rw [hsum1, hinf0, mul_zero, sub_zero]
    · have hR_res_inf : R.restrict k (RatFunc k) ≠ Place.infty k :=
        mt (eq_inftyPlace_iff k q hq hq_odd).mpr hRinf
      have hR_res_not_B : ∀ a ∈ B,
          R.restrict k (RatFunc k) ≠ Place.adicOfIrreducible (irreducible_X_sub_C a) := by
        intro a haB hres
        have ha := (Finset.mem_filter.mp haB).2
        have hdeg1 := ((kummer_fibre_at_base hq hq_odd ha).1 R hres).2.2.1
        rcases hdeg1_or hdeg1 with hinf | ⟨pt, hpt⟩
        · exact hRinf hinf
        · exact hR ⟨pt, hpt⟩
      have hsum0 : ∑ a ∈ B, (WeilDivisor.ofPoint (Place.adicOfIrreducible
          (irreducible_X_sub_C a))).coeff (R.restrict k (RatFunc k)) = 0 :=
        Finset.sum_eq_zero fun a haB ↦
          WeilDivisor.coeff_ofPoint_of_ne (hR_res_not_B a haB)
      have hinf0 : (WeilDivisor.ofPoint (Place.infty k)).coeff (R.restrict k (RatFunc k)) = 0 :=
        WeilDivisor.coeff_ofPoint_of_ne hR_res_inf
      have hR_coeff0 : (affineEvalDivisor k q hq hq_odd).coeff R = 0 := by
        rw [affineEvalDivisor]
        exact Divisor.coeff_goppaEvalDivisor_of_forall_ne (fun pt hpt ↦ hR ⟨pt, hpt⟩)
      rw [hsum0, hinf0, mul_zero, sub_zero, mul_zero, hR_coeff0,
        WeilDivisor.coeff_ofPoint_of_ne hRinf, mul_zero, sub_zero]

/-- Concrete standing-hypothesis witness over `𝔽_9 = GaloisField 3 2` (`q = 3`):
`genus = 1`, `15` affine rational points, `16` total degree-`1` places, and Hasse–Weil
maximality. -/
theorem witness_q3_points_and_genus :
    let k := GaloisField 3 2
    have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hq : Nat.card k = 3 ^ 2 := GaloisField.card 3 2 (by decide)
    have hodd : Odd 3 := by decide
    let _ : Fact (Irreducible (equationPolynomial k 3)) := factIrreducible hq hodd
    genus k (FunctionField k 3) = 1 ∧
      Nat.card (AffinePoint k 3) = 15 ∧
      Nat.card {P : Place k (FunctionField k 3) // P.degree = 1} = 16 ∧
      PaperLib.FunctionField.IsHasseWeilMaximal k (FunctionField k 3) := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hq : Nat.card (GaloisField 3 2) = 3 ^ 2 := GaloisField.card 3 2 (by decide)
  have hodd : Odd 3 := by decide
  let _ : Fact (Irreducible (equationPolynomial (GaloisField 3 2) 3)) := factIrreducible hq hodd
  refine ⟨?_, ?_, ?_, isHasseWeilMaximal_curve (GaloisField 3 2) 3 hq hodd⟩
  · simpa using genus_eq (GaloisField 3 2) 3 hq hodd
  · simpa using natCard_affinePoint_eq (GaloisField 3 2) 3 hq hodd
  · simpa using natCard_degree_one_places (GaloisField 3 2) 3 hq hodd

end EvaluationDivisor

end

end Papers.arxiv_2404_08132
