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

public import PaperLib.InformationTheory.Coding.HermitianDual
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.Algebra.Polynomial.AdditivePolynomial
public import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Additive.Genus
public import TauCeti.FieldTheory.FunctionField.Differential.Comparison

import TauCeti.FieldTheory.FunctionField.ArtinSchreier.Additive.Basic
import TauCeti.FieldTheory.FunctionField.Divisor.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.Extension.ArtinSchreier.Additive

/-!
# The Maximal Curve `y ^ q + y = x ^ ((q + 1) / 2)` over `𝔽_{q^2}`

This module constructs the Fuhrmann–Garcia–Torres maximal curve `𝒳 : y ^ q + y = x ^ ((q + 1) / 2)`
over any finite field `k` of cardinality `q ^ 2` with `q` an odd prime power, and establishes its
ramification, valuations at infinity, genus `g = (q - 1) ^ 2 / 4`, different divisor, and
canonical divisor `div(dx) = (2g - 2) P_∞`.

## Main declarations

* `Papers.arxiv_2404_08132.traceZeroSubgroup`,
  `Papers.arxiv_2404_08132.ratFuncTraceZeroSubgroup`: the additive subgroup
  `{c : k | c ^ q + c = 0}` of order `q` and its lift to `RatFunc k` with polynomial `X ^ q + X`.
* `Papers.arxiv_2404_08132.equationPolynomial`,
  `Papers.arxiv_2404_08132.FunctionField`,
  `Papers.arxiv_2404_08132.genX`, `Papers.arxiv_2404_08132.genY`:
  the defining polynomial `Y ^ q + Y - x ^ ((q + 1) / 2)`, the function field `k(x, y)`, and its
  coordinate generators.
* `Papers.arxiv_2404_08132.inftyPlace`,
  `Papers.arxiv_2404_08132.ord_inftyPlace_genX`,
  `Papers.arxiv_2404_08132.ord_inftyPlace_genY`,
  `Papers.arxiv_2404_08132.two_mul_genus_sub_two`, `Papers.arxiv_2404_08132.genus_eq`,
  `Papers.arxiv_2404_08132.weilDifferentialDivisor_dx`:
  unique degree-`1` place at infinity, pole orders `-q` and `-(q + 1) / 2`, genus `(q - 1)^2 / 4`,
  and canonical divisor `div(dx) = (2g - 2) P_∞`.

## Source correspondence

* `access.tex`: Section 1 (`\label{xxx}`, lines 102–105) and
  Section 3 standing setup (lines 161, 170, 173).
-/

public section

namespace Papers.arxiv_2404_08132

noncomputable section

open Polynomial
open scoped IntermediateField
open TauCeti TauCeti.AlgebraicGeometry

/-! ### 1. Trace-zero subgroup and additive polynomial `X ^ q + X` -/

section TraceZero

private lemma natCast_eq_zero_of_natCard_eq_sq {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) : (q : k) = 0 := by
  let _ := Fintype.ofFinite k
  obtain ⟨n, hp, hcard⟩ := FiniteField.card k (ringChar k)
  have hdvd : ringChar k ∣ q ^ 2 := by
    rw [← Nat.card_eq_fintype_card, hq] at hcard
    exact ⟨ringChar k ^ ((n : ℕ) - 1), by
      rw [← pow_succ', Nat.sub_add_cancel n.pos, hcard]⟩
  exact (CharP.cast_eq_zero_iff k (ringChar k) q).mpr (hp.dvd_of_dvd_pow hdvd)

private lemma odd_to_three_le {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) : 3 ≤ q := by
  have h1 : 1 < q := FiniteField.one_lt_of_natCard_eq_sq hq
  obtain ⟨r, rfl⟩ := hq_odd
  omega

/-- The additive subgroup `{c : k | c ^ q + c = 0}` of `k` when `Nat.card k = q ^ 2`. -/
def traceZeroSubgroup (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) : AddSubgroup k :=
  ((FiniteField.qFrobeniusEquiv k q hq).toRingHom.toAddMonoidHom + AddMonoidHom.id k).ker

/-- Characterization of membership in `traceZeroSubgroup`. -/
@[simp]
theorem mem_traceZeroSubgroup_iff {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) {c : k} :
    c ∈ traceZeroSubgroup k q hq ↔ c ^ q + c = 0 := by
  simp [traceZeroSubgroup, FiniteField.qFrobeniusEquiv_apply]

private lemma X_pow_add_X_dvd_X_pow_sq_sub_X {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) :
    (X ^ q + X : k[X]) ∣ (X ^ (q ^ 2) - X : k[X]) := by
  have h3 : 3 ≤ q := odd_to_three_le hq hq_odd
  have heven : Even (q + 1) := hq_odd.add_odd odd_one
  have hfac1 : (X ^ q + X : k[X]) = X * (X ^ (q - 1) - (-1 : k[X])) := by
    rw [sub_neg_eq_add, mul_add, mul_one, ← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ q)]
  have hfac2 :
      (X ^ (q ^ 2) - X : k[X]) = X * ((X ^ (q - 1)) ^ (q + 1) - (-1 : k[X]) ^ (q + 1)) := by
    rw [heven.neg_pow, one_pow, ← pow_mul, mul_sub, mul_one, ← pow_succ',
      show (q - 1) * (q + 1) + 1 = q ^ 2 by zify [show 1 ≤ q by omega]; ring]
  rw [hfac1, hfac2]
  exact mul_dvd_mul_left X (sub_dvd_pow_sub_pow (X ^ (q - 1) : k[X]) (-1) (q + 1))

private lemma separable_X_pow_add_X {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) : Separable (X ^ q + X : k[X]) := by
  have hq0 : (q : k) = 0 := natCast_eq_zero_of_natCard_eq_sq hq
  have hder : derivative (X ^ q + X : k[X]) = 1 := by
    simp [derivative_add, derivative_X_pow, hq0]
  change IsCoprime (X ^ q + X : k[X]) (derivative (X ^ q + X : k[X]))
  rw [hder]
  exact isCoprime_one_right

private lemma X_pow_add_X_ne_zero {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) : (X ^ q + X : k[X]) ≠ 0 := by
  have h3 : 3 ≤ q := odd_to_three_le hq hq_odd
  have hq1 : 1 ≠ q := by omega
  intro h
  have h1 := congrArg (fun p : k[X] ↦ p.coeff 1) h
  simp [coeff_X_pow, hq1] at h1

private lemma splits_X_pow_add_X {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) : (X ^ q + X : k[X]).Splits := by
  let _ := Fintype.ofFinite k
  have hspl : (X ^ Fintype.card k - X : k[X]).Splits := by
    rw [splits_iff_card_roots, FiniteField.roots_X_pow_card_sub_X,
      ← Nat.card_eq_fintype_card, natDegree_X_pow_sub_X Finite.one_lt_card]
    exact Finset.card_univ.trans Nat.card_eq_fintype_card.symm
  have hdvd : (X ^ q + X : k[X]) ∣ (X ^ Fintype.card k - X : k[X]) := by
    rw [← Nat.card_eq_fintype_card, hq]
    exact X_pow_add_X_dvd_X_pow_sq_sub_X hq hq_odd
  have hne : (X ^ Fintype.card k - X : k[X]) ≠ 0 := fun h ↦ by
    rw [← Nat.card_eq_fintype_card] at h
    have hlt : 1 < Nat.card k := Finite.one_lt_card
    have hdeg := natDegree_X_pow_sub_X (R := k) hlt
    rw [h, natDegree_zero] at hdeg
    omega
  exact hspl.of_dvd hne hdvd

private lemma natDegree_X_pow_add_X {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) : (X ^ q + X : k[X]).natDegree = q := by
  have h3 : 3 ≤ q := odd_to_three_le hq hq_odd
  rw [natDegree_add_eq_left_of_degree_lt]
  · exact natDegree_X_pow q
  · rw [degree_X, degree_X_pow]
    exact_mod_cast (by omega : 1 < q)

private lemma monic_X_pow_add_X {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) : (X ^ q + X : k[X]).Monic := by
  have h3 : 3 ≤ q := odd_to_three_le hq hq_odd
  refine monic_X_pow_add ?_
  rw [degree_X]
  exact_mod_cast (by omega : 1 < q)

private lemma mem_roots_X_pow_add_X_iff {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) {c : k} :
    c ∈ (X ^ q + X : k[X]).roots ↔ c ∈ traceZeroSubgroup k q hq := by
  rw [mem_roots (X_pow_add_X_ne_zero hq hq_odd), IsRoot.def, eval_add, eval_pow, eval_X,
    mem_traceZeroSubgroup_iff]

noncomputable instance instFintypeTraceZeroSubgroup {k : Type*} [Field k] [Finite k] {q : ℕ}
    {hq : Nat.card k = q ^ 2} : Fintype (traceZeroSubgroup k q hq) :=
  Fintype.ofFinite _

/-- The additive subgroup `traceZeroSubgroup k q hq` has cardinality `q`. -/
theorem natCard_traceZeroSubgroup (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) :
    Nat.card (traceZeroSubgroup k q hq) = q := by
  classical
  let _ := Fintype.ofFinite k
  have hroots : ((X ^ q + X : k[X]).roots.toFinset : Finset k) =
      (Finset.univ.filter (· ∈ traceZeroSubgroup k q hq)) := by
    ext c
    simp [mem_roots_X_pow_add_X_iff hq hq_odd]
  have hcard : (X ^ q + X : k[X]).roots.card = q := by
    rw [splits_iff_card_roots.mp (splits_X_pow_add_X hq hq_odd),
      natDegree_X_pow_add_X hq hq_odd]
  have hnodup : (X ^ q + X : k[X]).roots.Nodup := nodup_roots (separable_X_pow_add_X hq)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← hroots,
    Multiset.toFinset_card_of_nodup hnodup, hcard]

/-- The additive polynomial of `traceZeroSubgroup k q hq` is `X ^ q + X`. -/
theorem additivePolynomial_traceZeroSubgroup (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) :
    (traceZeroSubgroup k q hq).additivePolynomial = (X ^ q + X : k[X]) := by
  classical
  let _ := Fintype.ofFinite k
  have hnodup : (X ^ q + X : k[X]).roots.Nodup := nodup_roots (separable_X_pow_add_X hq)
  have hprod : ∏ c ∈ (X ^ q + X : k[X]).roots.toFinset, (X - C c) = X ^ q + X := by
    rw [Finset.prod_eq_multiset_prod, Multiset.toFinset_val, Multiset.dedup_eq_self.mpr hnodup]
    exact prod_multiset_X_sub_C_of_monic_of_roots_card_eq (monic_X_pow_add_X hq hq_odd)
      (splits_iff_card_roots.mp (splits_X_pow_add_X hq hq_odd))
  have hsub : (X ^ q + X : k[X]).roots.toFinset =
      Finset.univ.filter (· ∈ traceZeroSubgroup k q hq) := by
    ext c
    simp [mem_roots_X_pow_add_X_iff hq hq_odd]
  rw [AddSubgroup.additivePolynomial_eq_prod, ← hprod, hsub]
  exact (Finset.prod_subtype (Finset.univ.filter (· ∈ traceZeroSubgroup k q hq))
    (p := (· ∈ traceZeroSubgroup k q hq))
    (fun _ ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])
    (fun c ↦ (X - C c : k[X]))).symm

/-- The additive subgroup `traceZeroSubgroup k q hq` embedded into `RatFunc k`. -/
def ratFuncTraceZeroSubgroup (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) : AddSubgroup (RatFunc k) :=
  (traceZeroSubgroup k q hq).map (algebraMap k (RatFunc k)).toAddMonoidHom

/-- Characterization of membership in `ratFuncTraceZeroSubgroup`. -/
@[simp]
theorem mem_ratFuncTraceZeroSubgroup_iff {k : Type*} [Field k] [Finite k] {q : ℕ}
    {hq : Nat.card k = q ^ 2} {c : RatFunc k} :
    c ∈ ratFuncTraceZeroSubgroup k q hq ↔
      ∃ c₀ ∈ traceZeroSubgroup k q hq, algebraMap k (RatFunc k) c₀ = c :=
  AddSubgroup.mem_map

/-- Equivalence between `traceZeroSubgroup` and `ratFuncTraceZeroSubgroup`. -/
noncomputable def ratFuncTraceZeroEquiv (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) : traceZeroSubgroup k q hq ≃ ratFuncTraceZeroSubgroup k q hq where
  toFun c := ⟨algebraMap k (RatFunc k) c.1, mem_ratFuncTraceZeroSubgroup_iff.mpr ⟨c.1, c.2, rfl⟩⟩
  invFun c :=
    ⟨(mem_ratFuncTraceZeroSubgroup_iff.mp c.2).choose,
      (mem_ratFuncTraceZeroSubgroup_iff.mp c.2).choose_spec.1⟩
  left_inv c := Subtype.ext <| (algebraMap k (RatFunc k)).injective <| by
    simpa using (mem_ratFuncTraceZeroSubgroup_iff.mp
      (mem_ratFuncTraceZeroSubgroup_iff.mpr ⟨c.1, c.2, rfl⟩)).choose_spec.2
  right_inv c := Subtype.ext (mem_ratFuncTraceZeroSubgroup_iff.mp c.2).choose_spec.2

/-- `ratFuncTraceZeroSubgroup` is finite. -/
theorem finite_ratFuncTraceZeroSubgroup (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) : Finite (ratFuncTraceZeroSubgroup k q hq) :=
  Finite.of_equiv _ (ratFuncTraceZeroEquiv k q hq)

noncomputable instance instFintypeRatFuncTraceZeroSubgroup {k : Type*} [Field k] [Finite k] {q : ℕ}
    {hq : Nat.card k = q ^ 2} : Fintype (ratFuncTraceZeroSubgroup k q hq) :=
  let _ := finite_ratFuncTraceZeroSubgroup k q hq
  Fintype.ofFinite _

/-- Elements of `ratFuncTraceZeroSubgroup` are constants, hence algebraic over `k`. -/
theorem isAlgebraic_of_mem_ratFuncTraceZeroSubgroup (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) {c : RatFunc k}
    (hc : c ∈ ratFuncTraceZeroSubgroup k q hq) : IsAlgebraic k c := by
  obtain ⟨c₀, -, rfl⟩ := mem_ratFuncTraceZeroSubgroup_iff.mp hc
  exact isAlgebraic_algebraMap c₀

/-- `ratFuncTraceZeroSubgroup k q hq` has cardinality `q`. -/
theorem natCard_ratFuncTraceZeroSubgroup (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) :
    Nat.card (ratFuncTraceZeroSubgroup k q hq) = q := by
  rw [← Nat.card_congr (ratFuncTraceZeroEquiv k q hq)]
  exact natCard_traceZeroSubgroup k q hq hq_odd

/-- The additive polynomial of `ratFuncTraceZeroSubgroup k q hq` is `X ^ q + X`. -/
theorem additivePolynomial_ratFuncTraceZeroSubgroup (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) :
    (ratFuncTraceZeroSubgroup k q hq).additivePolynomial = (X ^ q + X : (RatFunc k)[X]) := by
  classical
  let _ := Fintype.ofFinite k
  let e := ratFuncTraceZeroEquiv k q hq
  have he : (traceZeroSubgroup k q hq).additivePolynomial.map (algebraMap k (RatFunc k)) =
      (ratFuncTraceZeroSubgroup k q hq).additivePolynomial := by
    rw [AddSubgroup.additivePolynomial_eq_prod, AddSubgroup.additivePolynomial_eq_prod,
      Polynomial.map_prod]
    refine Fintype.prod_equiv e _ _ fun c ↦ ?_
    simp [e, ratFuncTraceZeroEquiv, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C]
  rw [← he, additivePolynomial_traceZeroSubgroup k q hq hq_odd]
  simp [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X]

end TraceZero

/-! ### 2. Curve construction, valuations, genus, and canonical divisor -/

section CurveConstruction

/-- The defining polynomial `Y ^ q + Y - x ^ ((q + 1) / 2)` over `RatFunc k`. -/
def equationPolynomial (k : Type*) [Field k] (q : ℕ) : (RatFunc k)[X] :=
  X ^ q + X - C (RatFunc.X ^ ((q + 1) / 2))

/-- Definitional expansion of `equationPolynomial`. -/
theorem equationPolynomial_def (k : Type*) [Field k] (q : ℕ) :
    equationPolynomial k q = X ^ q + X - C (RatFunc.X ^ ((q + 1) / 2)) := by
  rfl

/-- The function field of `y ^ q + y = x ^ ((q + 1) / 2)` over `k`. -/
abbrev FunctionField (k : Type*) [Field k] (q : ℕ) := AdjoinRoot (equationPolynomial k q)

scoped instance instFiniteDimensionalFunctionField (k : Type*) [Field k] (q : ℕ)
    [hf : Fact (Irreducible (equationPolynomial k q))] :
    FiniteDimensional (RatFunc k) (FunctionField k q) :=
  (AdjoinRoot.powerBasis hf.out.ne_zero).finite

scoped instance instIsIntegralFunctionField (k : Type*) [Field k] (q : ℕ)
    [hf : Fact (Irreducible (equationPolynomial k q))] :
    Algebra.IsIntegral (RatFunc k) (FunctionField k q) :=
  Algebra.IsIntegral.of_finite (RatFunc k) (FunctionField k q)

/-- The coordinate `x` in `FunctionField k q`. -/
def genX (k : Type*) [Field k] (q : ℕ) : FunctionField k q :=
  algebraMap (RatFunc k) (FunctionField k q) RatFunc.X

/-- Definitional expansion of `genX`. -/
theorem genX_def (k : Type*) [Field k] (q : ℕ) :
    genX k q = algebraMap (RatFunc k) (FunctionField k q) RatFunc.X := by
  rfl

/-- The coordinate `y` in `FunctionField k q`. -/
def genY (k : Type*) [Field k] (q : ℕ) : FunctionField k q :=
  AdjoinRoot.root (equationPolynomial k q)

/-- Definitional expansion of `genY`. -/
theorem genY_def (k : Type*) [Field k] (q : ℕ) :
    genY k q = AdjoinRoot.root (equationPolynomial k q) := by
  rfl

/-- The curve equation `y ^ q + y = x ^ ((q + 1) / 2)` in `FunctionField k q`. -/
theorem genY_pow_add_genY (k : Type*) [Field k] (q : ℕ) :
    genY k q ^ q + genY k q = genX k q ^ ((q + 1) / 2) := by
  have h := AdjoinRoot.eval₂_root (equationPolynomial k q)
  rw [equationPolynomial_def, eval₂_sub, eval₂_add, eval₂_X_pow, eval₂_X, eval₂_C] at h
  rw [genY_def, genX_def, ← map_pow]
  exact sub_eq_zero.mp h

private lemma ord_infty_gen_rhs {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) :
    (Place.infty k).ord (RatFunc.X ^ ((q + 1) / 2) - aeval (0 : RatFunc k)
        (ratFuncTraceZeroSubgroup k q hq).additivePolynomial) =
      -(((q + 1) / 2 : ℕ) : ℤ) := by
  rw [additivePolynomial_ratFuncTraceZeroSubgroup k q hq hq_odd, map_add, map_pow, aeval_X,
    zero_pow (by have := odd_to_three_le hq hq_odd; omega), zero_add, sub_zero, Place.ord_pow,
    Place.ord_infty, RatFunc.intDegree_X]
  ring

private lemma coprime_q_half_succ {q : ℕ} (hq_odd : Odd q) : Nat.Coprime q ((q + 1) / 2) := by
  refine Nat.coprime_of_dvd fun p hp hd1 hd2 ↦ ?_
  have heven : 2 ∣ q + 1 := Even.two_dvd (hq_odd.add_odd odd_one)
  have hmul : 2 * ((q + 1) / 2) = q + 1 := Nat.mul_div_cancel' heven
  have hdvd1 : p ∣ 1 := by
    have : p ∣ q + 1 := hmul ▸ hd2.mul_left 2
    exact (Nat.dvd_add_right hd1).mp this
  exact hp.not_dvd_one hdvd1

private lemma gcd_q_half_succ {q : ℕ} (hq_odd : Odd q) :
    Int.gcd q (-(((q + 1) / 2 : ℕ) : ℤ)) = 1 := by
  rw [Int.gcd_neg, Int.gcd_natCast_natCast]
  exact coprime_q_half_succ hq_odd

/-- The polynomial `Y ^ q + Y - x ^ ((q + 1) / 2)` is irreducible over `RatFunc k`. -/
theorem irreducible_equationPolynomial {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) :
    Irreducible (equationPolynomial k q) := by
  have h3 : 3 ≤ q := odd_to_three_le hq hq_odd
  have hmonic : (equationPolynomial k q).Monic := by
    rw [equationPolynomial_def, add_sub_assoc]
    refine monic_X_pow_add ?_
    exact (degree_X_sub_C_le _).trans_lt (by exact_mod_cast (by omega : 1 < q))
  have hdeg : (equationPolynomial k q).natDegree = q := by
    rw [equationPolynomial_def, add_sub_assoc, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
    rw [degree_X_pow]
    exact (degree_X_sub_C_le _).trans_lt (by exact_mod_cast (by omega : 1 < q))
  rw [hmonic.irreducible_iff_natDegree]
  refine ⟨fun h1 ↦ by
    have := congrArg natDegree h1
    rw [hdeg, natDegree_one] at this
    omega, ?_⟩
  intro f g hf hg hfg
  by_contra hnot
  push Not at hnot
  have hf_nunit : ¬ IsUnit f := fun hu ↦ hnot.1 (natDegree_eq_zero_of_isUnit hu)
  obtain ⟨r, hirrr, hrdvd⟩ := WfDvdMonoid.exists_irreducible_factor hf_nunit hf.ne_zero
  let g₀ : (RatFunc k)[X] := r * C r.leadingCoeff⁻¹
  have hg₀_unit : IsUnit (C r.leadingCoeff⁻¹) :=
    isUnit_C.mpr (inv_ne_zero (leadingCoeff_ne_zero.mpr hirrr.ne_zero)).isUnit
  have hg₀_assoc : Associated r g₀ := associated_mul_unit_right r _ hg₀_unit
  have hg₀_irr : Irreducible g₀ := hg₀_assoc.irreducible hirrr
  have hg₀_monic : g₀.Monic := monic_mul_leadingCoeff_inv hirrr.ne_zero
  have hg₀_dvd_f : g₀ ∣ f := dvd_trans hg₀_assoc.symm.dvd hrdvd
  have hg₀_dvd : g₀ ∣ equationPolynomial k q := dvd_trans hg₀_dvd_f ⟨g, hfg.symm⟩
  have : Fact (Irreducible g₀) := ⟨hg₀_irr⟩
  let L := AdjoinRoot g₀
  let yL : L := AdjoinRoot.root g₀
  have hgen : (RatFunc k)⟮yL⟯ = ⊤ := IntermediateField.adjoin_root_eq_top g₀
  have hy_eq : aeval yL (ratFuncTraceZeroSubgroup k q hq).additivePolynomial =
      algebraMap (RatFunc k) L (RatFunc.X ^ ((q + 1) / 2)) := by
    have h0 : aeval yL (equationPolynomial k q) = 0 := by
      have hg0 : aeval yL g₀ = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
      obtain ⟨r₀, hr₀⟩ := hg₀_dvd
      rw [hr₀, map_mul, hg0, zero_mul]
    rw [additivePolynomial_ratFuncTraceZeroSubgroup k q hq hq_odd]
    rw [equationPolynomial_def, map_sub, aeval_C, sub_eq_zero] at h0
    exact h0
  have hcard : Fintype.card (ratFuncTraceZeroSubgroup k q hq) = q := by
    rw [← Nat.card_eq_fintype_card]; exact natCard_ratFuncTraceZeroSubgroup k q hq hq_odd
  have _ : FiniteDimensional (RatFunc k) L := (AdjoinRoot.powerBasis hg₀_irr.ne_zero).finite
  have _ : Algebra.IsIntegral (RatFunc k) L := Algebra.IsIntegral.of_finite (RatFunc k) L
  have hfin := TauCeti.finrank_eq_card_of_exists_reduced_additivePolynomial_pole
    (ratFuncTraceZeroSubgroup k q hq) (IsFunctionField.ratFunc k)
    (fun _ hc ↦ isAlgebraic_of_mem_ratFuncTraceZeroSubgroup k q hq hc)
    hgen hy_eq (Place.infty k)
    ⟨0, by rw [ord_infty_gen_rhs hq hq_odd]; omega,
      by rw [hcard, ord_infty_gen_rhs hq hq_odd]; exact gcd_q_half_succ hq_odd⟩
  have hyL0 : aeval yL g₀ = 0 := by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hmin : minpoly (RatFunc k) yL = g₀ :=
    (minpoly.eq_of_irreducible_of_monic hg₀_irr hyL0 hg₀_monic).symm
  have hnatL : Module.finrank (RatFunc k) L = g₀.natDegree := by
    rw [← IntermediateField.finrank_top', ← hgen,
      IntermediateField.adjoin.finrank (IsIntegral.of_finite (RatFunc k) yL)]
    exact congrArg Polynomial.natDegree hmin
  have hle : g₀.natDegree ≤ f.natDegree := natDegree_le_of_dvd hg₀_dvd_f hf.ne_zero
  have hsum : f.natDegree + g.natDegree = q := by
    rw [← hf.natDegree_mul hg, hfg, hdeg]
  rw [hnatL, hcard] at hfin
  omega

/-- `Fact` wrapper for irreducibility of `equationPolynomial k q`. -/
theorem factIrreducible {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) :
    Fact (Irreducible (equationPolynomial k q)) :=
  ⟨irreducible_equationPolynomial hq hq_odd⟩

section CurveAPI

private lemma adjoin_genY_eq_top (k : Type*) [Field k] (q : ℕ)
    [Fact (Irreducible (equationPolynomial k q))] :
    (RatFunc k)⟮genY k q⟯ = ⊤ := by
  rw [genY_def]
  exact IntermediateField.adjoin_root_eq_top (equationPolynomial k q)

private lemma aeval_genY_eq (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    aeval (genY k q) (ratFuncTraceZeroSubgroup k q hq).additivePolynomial =
      algebraMap (RatFunc k) (FunctionField k q) (RatFunc.X ^ ((q + 1) / 2)) := by
  rw [additivePolynomial_ratFuncTraceZeroSubgroup k q hq hq_odd, map_add, map_pow, aeval_X,
    map_pow, ← genX_def]
  exact genY_pow_add_genY k q

/-- `[k(x, y) : k(x)] = q`. -/
theorem finrank_eq (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    Module.finrank (RatFunc k) (FunctionField k q) = q := by
  classical
  have hcard : Fintype.card (ratFuncTraceZeroSubgroup k q hq) = q := by
    rw [← Nat.card_eq_fintype_card]; exact natCard_ratFuncTraceZeroSubgroup k q hq hq_odd
  have h3 := odd_to_three_le hq hq_odd
  refine (TauCeti.finrank_eq_card_of_exists_reduced_additivePolynomial_pole
    (ratFuncTraceZeroSubgroup k q hq) (IsFunctionField.ratFunc k)
    (fun _ hc ↦ isAlgebraic_of_mem_ratFuncTraceZeroSubgroup k q hq hc)
    (adjoin_genY_eq_top k q) (aeval_genY_eq k q hq hq_odd) (Place.infty k)
    ⟨0, by rw [ord_infty_gen_rhs hq hq_odd]; omega,
      by rw [hcard, ord_infty_gen_rhs hq hq_odd]; exact gcd_q_half_succ hq_odd⟩).trans hcard

/-- `FunctionField k q` is an algebraic function field over `k`. -/
theorem isFunctionField (k : Type*) [Field k] (q : ℕ)
    [Fact (Irreducible (equationPolynomial k q))] :
    IsFunctionField k (FunctionField k q) :=
  (IsFunctionField.ratFunc k).finite_extension

/-- The exact constant field of `FunctionField k q` is `k`. -/
theorem isIntegrallyClosedIn (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    IsIntegrallyClosedIn k (FunctionField k q) := by
  classical
  have hcard : Fintype.card (ratFuncTraceZeroSubgroup k q hq) = q := by
    rw [← Nat.card_eq_fintype_card]; exact natCard_ratFuncTraceZeroSubgroup k q hq hq_odd
  have h3 := odd_to_three_le hq hq_odd
  exact TauCeti.isIntegrallyClosedIn_of_exists_reduced_additivePolynomial_pole
    (ratFuncTraceZeroSubgroup k q hq) (IsFunctionField.ratFunc k) isIntegrallyClosedIn_ratFunc
    (fun _ hc ↦ isAlgebraic_of_mem_ratFuncTraceZeroSubgroup k q hq hc)
    (adjoin_genY_eq_top k q) (aeval_genY_eq k q hq hq_odd) (Place.infty k)
    ⟨0, by rw [ord_infty_gen_rhs hq hq_odd]; omega,
      by rw [hcard, ord_infty_gen_rhs hq hq_odd]; exact gcd_q_half_succ hq_odd⟩

/-- `FunctionField k q` is Galois over `RatFunc k`. -/
theorem isGalois_ratFunc (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    IsGalois (RatFunc k) (FunctionField k q) := by
  classical
  exact (ratFuncTraceZeroSubgroup k q hq).isGalois_of_aeval_additivePolynomial_eq
    (aeval_genY_eq k q hq hq_odd) (adjoin_genY_eq_top k q)

/-- `genX k q` is transcendental over `k`. -/
theorem transcendental_genX (k : Type*) [Field k] (q : ℕ)
    [Fact (Irreducible (equationPolynomial k q))] :
    Transcendental k (genX k q) := by
  rw [genX_def]
  exact (transcendental_algebraMap_iff
    (FaithfulSMul.algebraMap_injective (RatFunc k) (FunctionField k q))).mpr
    RatFunc.transcendental_X

/-- `FunctionField k q` is separable over `k(x)`. -/
theorem isSeparable_adjoin_genX (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    Algebra.IsSeparable k⟮genX k q⟯ (FunctionField k q) := by
  have : IsGalois (RatFunc k) (FunctionField k q) := isGalois_ratFunc k q hq hq_odd
  rw [genX_def]
  exact (isSeparable_adjoin_algebraMap_X_iff (k := k) (F := FunctionField k q)).mpr inferInstance

/-- `genX k q` is nonzero. -/
theorem genX_ne_zero (k : Type*) [Field k] (q : ℕ)
    [Fact (Irreducible (equationPolynomial k q))] :
    genX k q ≠ 0 :=
  (transcendental_genX k q).ne_zero

private theorem existsUnique_restrict_eq_infty (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    ∃ P : Place k (FunctionField k q), P.restrict k (RatFunc k) = Place.infty k ∧
      P.degree = 1 ∧ ∀ Q : Place k (FunctionField k q),
        Q.restrict k (RatFunc k) = Place.infty k → Q = P := by
  classical
  have hcard : Fintype.card (ratFuncTraceZeroSubgroup k q hq) = q := by
    rw [← Nat.card_eq_fintype_card]; exact natCard_ratFuncTraceZeroSubgroup k q hq hq_odd
  have h3 := odd_to_three_le hq hq_odd
  obtain ⟨P, hP⟩ := Place.restrict_surjective_of_finiteDimensional
    (IsFunctionField.ratFunc k) (isFunctionField k q) (Place.infty k)
  dsimp only at hP
  have htot : Place.IsTotallyRamified (RatFunc k) P :=
    Place.isTotallyRamified_of_exists_reduced_additivePolynomial_pole k (RatFunc k)
      (ratFuncTraceZeroSubgroup k q hq)
      (fun _ hc ↦ isAlgebraic_of_mem_ratFuncTraceZeroSubgroup k q hq hc)
      (adjoin_genY_eq_top k q) (aeval_genY_eq k q hq hq_odd)
      ⟨0, by rw [hP, ord_infty_gen_rhs hq hq_odd]; omega,
        by rw [hcard, hP, ord_infty_gen_rhs hq hq_odd]; exact gcd_q_half_succ hq_odd⟩
  refine ⟨P, hP, ?_, fun Q hQ ↦ Place.eq_of_isTotallyRamified k (RatFunc k) htot (hQ.trans hP.symm)⟩
  rw [Place.degree_eq_degree_restrict_mul_relativeDegree k (RatFunc k), hP, Place.degree_infty,
    Place.relativeDegree_eq_one_of_isTotallyRamified k (RatFunc k) htot]

/-- The unique place `P_∞` of `FunctionField k q` lying above `Place.infty k`. -/
def inftyPlace (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] : Place k (FunctionField k q) :=
  (existsUnique_restrict_eq_infty k q hq hq_odd).choose

/-- `P_∞` restricts to `Place.infty k`. -/
@[simp]
theorem restrict_inftyPlace (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    (inftyPlace k q hq hq_odd).restrict k (RatFunc k) = Place.infty k :=
  (existsUnique_restrict_eq_infty k q hq hq_odd).choose_spec.1

/-- `P_∞` has degree `1`. -/
@[simp]
theorem degree_inftyPlace (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    (inftyPlace k q hq hq_odd).degree = 1 :=
  (existsUnique_restrict_eq_infty k q hq hq_odd).choose_spec.2.1

/-- A place equals `inftyPlace` iff it restricts to `Place.infty k`. -/
theorem eq_inftyPlace_iff (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] {P : Place k (FunctionField k q)} :
    P = inftyPlace k q hq hq_odd ↔ P.restrict k (RatFunc k) = Place.infty k :=
  ⟨fun h ↦ h ▸ restrict_inftyPlace k q hq hq_odd,
    (existsUnique_restrict_eq_infty k q hq hq_odd).choose_spec.2.2 P⟩

/-- `P_∞` has ramification index `q` over `k(x)`. -/
theorem ramificationIdx_inftyPlace (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    Place.ramificationIdx (RatFunc k) (inftyPlace k q hq hq_odd) = q := by
  classical
  have hcard : Fintype.card (ratFuncTraceZeroSubgroup k q hq) = q := by
    rw [← Nat.card_eq_fintype_card]; exact natCard_ratFuncTraceZeroSubgroup k q hq hq_odd
  have h3 := odd_to_three_le hq hq_odd
  refine (Place.ramificationIdx_eq_card_of_exists_reduced_additivePolynomial_pole k (RatFunc k)
    (ratFuncTraceZeroSubgroup k q hq)
    (fun _ hc ↦ isAlgebraic_of_mem_ratFuncTraceZeroSubgroup k q hq hc)
    (adjoin_genY_eq_top k q) (aeval_genY_eq k q hq hq_odd)
    ⟨0, by rw [restrict_inftyPlace k q hq hq_odd, ord_infty_gen_rhs hq hq_odd]; omega,
      by rw [hcard, restrict_inftyPlace k q hq hq_odd, ord_infty_gen_rhs hq hq_odd]
         exact gcd_q_half_succ hq_odd⟩).trans hcard

/-- Exact order of `genX` at `P_∞`: `-q`. -/
@[simp]
theorem ord_inftyPlace_genX (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    (inftyPlace k q hq hq_odd).ord (genX k q) = -(q : ℤ) := by
  rw [genX_def, Place.ord_algebraMap_restrict k (RatFunc k), ramificationIdx_inftyPlace,
    restrict_inftyPlace, Place.ord_infty, RatFunc.intDegree_X]
  ring

/-- Exact order of `genY` at `P_∞`: `-((q + 1) / 2)`. -/
@[simp]
theorem ord_inftyPlace_genY (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    (inftyPlace k q hq hq_odd).ord (genY k q) = -(((q + 1) / 2 : ℕ) : ℤ) := by
  classical
  have hcard : Fintype.card (ratFuncTraceZeroSubgroup k q hq) = q := by
    rw [← Nat.card_eq_fintype_card]; exact natCard_ratFuncTraceZeroSubgroup k q hq hq_odd
  have h3 := odd_to_three_le hq hq_odd
  have hord : ((inftyPlace k q hq hq_odd).restrict k (RatFunc k)).ord
      (RatFunc.X ^ ((q + 1) / 2)) = -(((q + 1) / 2 : ℕ) : ℤ) := by
    rw [restrict_inftyPlace, Place.ord_pow, Place.ord_infty, RatFunc.intDegree_X]; ring
  exact (Place.ord_eq_of_aeval_additivePolynomial_eq_of_gcd_ord_eq_one k (RatFunc k)
    (ratFuncTraceZeroSubgroup k q hq)
    (fun _ hc ↦ isAlgebraic_of_mem_ratFuncTraceZeroSubgroup k q hq hc)
    (adjoin_genY_eq_top k q) (aeval_genY_eq k q hq hq_odd)
    (by rw [hord]; omega) (by rw [hcard, hord]; exact gcd_q_half_succ hq_odd)).trans hord

/-- `genY k q` is nonzero. -/
theorem genY_ne_zero (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    genY k q ≠ 0 := by
  intro h
  have hord := ord_inftyPlace_genY k q hq hq_odd
  rw [h, Place.ord_zero] at hord
  have := odd_to_three_le hq hq_odd
  omega

/-- `genX` is regular at every place other than `P_∞`. -/
theorem genX_mem_integers_of_ne_inftyPlace (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] {P : Place k (FunctionField k q)}
    (hP : P ≠ inftyPlace k q hq hq_odd) : genX k q ∈ P.integers := by
  rw [genX_def]
  have hne : P.restrict k (RatFunc k) ≠ Place.infty k :=
    mt (eq_inftyPlace_iff k q hq hq_odd).mpr hP
  exact (Place.mem_integers_restrict_iff k (RatFunc k) P RatFunc.X).mp
    (not_not.mp (Place.X_notMem_integers_iff_eq_infty.not.mpr hne))

/-- `genY` is regular at every place other than `P_∞`. -/
theorem genY_mem_integers_of_ne_inftyPlace (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] {P : Place k (FunctionField k q)}
    (hP : P ≠ inftyPlace k q hq hq_odd) : genY k q ∈ P.integers := by
  classical
  have hXint := genX_mem_integers_of_ne_inftyPlace k q hq hq_odd hP
  have haev :
      aeval (genY k q) (ratFuncTraceZeroSubgroup k q hq).additivePolynomial ∈ P.integers := by
    rw [aeval_genY_eq k q hq hq_odd, map_pow, ← genX_def]
    exact pow_mem hXint _
  rw [Place.mem_integers_iff_ord_nonneg] at haev ⊢
  by_contra hlt
  push Not at hlt
  have hneg := (Place.ord_aeval_additivePolynomial_neg_iff k (RatFunc k)
    (ratFuncTraceZeroSubgroup k q hq)
    (fun _ hc ↦ isAlgebraic_of_mem_ratFuncTraceZeroSubgroup k q hq hc) (genY k q) (P' := P)).mpr hlt
  omega

private lemma reg_finite_rhs (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) {Q : Place k (RatFunc k)}
    (hQ : Q ≠ Place.infty k) :
    ∃ w : RatFunc k,
      (RatFunc.X ^ ((q + 1) / 2) - aeval w (ratFuncTraceZeroSubgroup k q hq).additivePolynomial) ∈
        Q.integers := by
  refine ⟨0, ?_⟩
  rw [additivePolynomial_ratFuncTraceZeroSubgroup k q hq hq_odd, map_add, map_pow, aeval_X,
    zero_pow (by have := odd_to_three_le hq hq_odd; omega), zero_add, sub_zero]
  exact pow_mem (not_not.mp (Place.X_notMem_integers_iff_eq_infty.not.mpr hQ)) _

/-- **Genus identity (doubled)**: `2 * g - 2 = (q - 1) ^ 2 / 2 - 2`. -/
theorem two_mul_genus_sub_two (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    2 * (genus k (FunctionField k q) : ℤ) - 2 = (((q - 1) ^ 2 / 2 : ℕ) : ℤ) - 2 := by
  classical
  have hcard : Fintype.card (ratFuncTraceZeroSubgroup k q hq) = q := by
    rw [← Nat.card_eq_fintype_card]; exact natCard_ratFuncTraceZeroSubgroup k q hq hq_odd
  have h3 : 3 ≤ q := odd_to_three_le hq hq_odd
  have hg := TauCeti.two_mul_genus_sub_two_eq_of_exists_reduced_additivePolynomial_poles
    (ratFuncTraceZeroSubgroup k q hq) (IsFunctionField.ratFunc k) isIntegrallyClosedIn_ratFunc
    (fun _ hc ↦ isAlgebraic_of_mem_ratFuncTraceZeroSubgroup k q hq hc)
    (adjoin_genY_eq_top k q) (aeval_genY_eq k q hq hq_odd) {Place.infty k}
    (fun _ ↦ (q + 1) / 2) ⟨Place.infty k, Finset.mem_singleton_self _⟩
    (fun P hP ↦ by
      rw [Finset.mem_singleton] at hP; subst hP
      refine ⟨0, ord_infty_gen_rhs hq hq_odd, ?_, ?_⟩
      · omega
      · rw [hcard]
        exact coprime_q_half_succ hq_odd)
    (fun P hP ↦ reg_finite_rhs k q hq hq_odd (by simpa using hP))
  rw [Finset.sum_singleton, Place.degree_infty, genus_ratFunc, hcard] at hg
  obtain ⟨r, rfl⟩ := hq_odd
  have hsub : 2 * r + 1 - 1 = 2 * r := by omega
  have hhalf : (2 * r + 1 + 1) / 2 = r + 1 := by omega
  have hsq : (2 * r) ^ 2 / 2 = 2 * r ^ 2 := by
    rw [show (2 * r) ^ 2 = 2 * (2 * r ^ 2) by ring, Nat.mul_div_cancel_left _ (by omega)]
  rw [hsub, hsq]
  rw [hhalf] at hg
  rw [hg]
  push_cast
  ring

/-- **Genus of `y ^ q + y = x ^ ((q + 1) / 2)`**: `g = (q - 1) ^ 2 / 4`. -/
theorem genus_eq (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    genus k (FunctionField k q) = (q - 1) ^ 2 / 4 := by
  have hg := two_mul_genus_sub_two k q hq hq_odd
  have h4 : 4 ∣ (q - 1) ^ 2 := by
    obtain ⟨r, rfl⟩ := hq_odd
    exact ⟨r ^ 2, by rw [show 2 * r + 1 - 1 = 2 * r by omega]; ring⟩
  have h2 : 2 ∣ (q - 1) ^ 2 := dvd_trans (by decide : 2 ∣ 4) h4
  omega

private lemma ratFuncAlgebraOfTranscendental_genX_eq (k : Type*) [Field k] (q : ℕ)
    [Fact (Irreducible (equationPolynomial k q))] :
    ratFuncAlgebraOfTranscendental (transcendental_genX k q) =
      (inferInstance : Algebra (RatFunc k) (FunctionField k q)) := by
  apply Algebra.algebra_ext
  intro r
  rw [algebraMap_ratFuncAlgebraOfTranscendental_apply]
  exact coe_algEquivOfTranscendental_algebraMap_X_apply r

private lemma different_ratFunc_eq_of_algebra_eq {k' F : Type*} [Field k'] [Field F]
    [Algebra k' F] {alg₁ alg₂ : Algebra (RatFunc k') F} (halg : alg₁ = alg₂)
    (h1 : let _ := alg₁; IsScalarTower k' (RatFunc k') F)
    (h2 : let _ := alg₁; FiniteDimensional (RatFunc k') F)
    (h3 : let _ := alg₁; Algebra.IsSeparable (RatFunc k') F)
    (h1' : let _ := alg₂; IsScalarTower k' (RatFunc k') F)
    (h2' : let _ := alg₂; FiniteDimensional (RatFunc k') F)
    (h3' : let _ := alg₂; Algebra.IsSeparable (RatFunc k') F) :
    (let _ := alg₁; let _ := h1; let _ := h2; let _ := h3
      Divisor.different k' F (IsFunctionField.ratFunc k')) =
    (let _ := alg₂; let _ := h1'; let _ := h2'; let _ := h3'
      Divisor.different k' F (IsFunctionField.ratFunc k')) := by
  subst halg; rfl

/-- The different divisor over `k(x)` is `(q - 1) * ((q + 1) / 2 + 1) • P_∞`. -/
theorem different_eq (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    let _ := isGalois_ratFunc k q hq hq_odd
    Divisor.different k (FunctionField k q) (IsFunctionField.ratFunc k) =
      (((q - 1) * ((q + 1) / 2 + 1) : ℕ) : ℤ) • WeilDivisor.ofPoint (inftyPlace k q hq hq_odd) := by
  classical
  have hcard : Fintype.card (ratFuncTraceZeroSubgroup k q hq) = q := by
    rw [← Nat.card_eq_fintype_card]; exact natCard_ratFuncTraceZeroSubgroup k q hq hq_odd
  have h3 := odd_to_three_le hq hq_odd
  have : IsGalois (RatFunc k) (FunctionField k q) := isGalois_ratFunc k q hq hq_odd
  have hdiv := Divisor.nsmul_different_eq_zsmul_conorm_of_aeval_additivePolynomial_eq (k' := k)
    (ratFuncTraceZeroSubgroup k q hq) (IsFunctionField.ratFunc k) (isFunctionField k q)
    (fun _ hc ↦ isAlgebraic_of_mem_ratFuncTraceZeroSubgroup k q hq hc)
    (adjoin_genY_eq_top k q) (aeval_genY_eq k q hq hq_odd) {Place.infty k}
    (fun _ ↦ (q + 1) / 2)
    (fun P hP ↦ by
      rw [Finset.mem_singleton] at hP; subst hP
      refine ⟨0, ord_infty_gen_rhs hq hq_odd, by omega, ?_⟩
      rw [hcard]
      exact coprime_q_half_succ hq_odd)
    (fun P hP ↦ reg_finite_rhs k q hq hq_odd (by simpa using hP))
  have hcon : Divisor.conorm k (FunctionField k q)
      (WeilDivisor.ofFinsetWithMultiplicity {Place.infty k} fun _ ↦ (q + 1) / 2 + 1) =
      (((q + 1) / 2 + 1 : ℕ) : ℤ) • (q : ℤ) • WeilDivisor.ofPoint (inftyPlace k q hq hq_odd) := by
    refine WeilDivisor.ext fun R ↦ ?_
    rw [Divisor.coeff_conorm, WeilDivisor.coeff_ofFinsetWithMultiplicity, WeilDivisor.coeff_zsmul,
      WeilDivisor.coeff_zsmul]
    rcases eq_or_ne R (inftyPlace k q hq hq_odd) with rfl | hR
    · have hin : (inftyPlace k q hq hq_odd).restrict k (RatFunc k) ∈
          ({Place.infty k} : Finset (Place k (RatFunc k))) := by
        rw [restrict_inftyPlace, Finset.mem_singleton]
      simp only [hin, ↓reduceIte, ramificationIdx_inftyPlace, WeilDivisor.coeff_ofPoint_self,
        mul_one, mul_comm]
    · have hne : R.restrict k (RatFunc k) ∉ ({Place.infty k} : Finset (Place k (RatFunc k))) := by
        rw [Finset.mem_singleton]
        exact mt (eq_inftyPlace_iff k q hq hq_odd).mpr hR
      simp only [hne, ↓reduceIte, Nat.cast_zero, WeilDivisor.coeff_ofPoint_of_ne hR, mul_zero]
  rw [hcard, hcon] at hdiv
  refine WeilDivisor.ext fun R ↦ ?_
  have hcoeff := congrArg (fun D : Divisor k (FunctionField k q) ↦ D.coeff R) hdiv
  simp only [WeilDivisor.coeff_nsmul, WeilDivisor.coeff_zsmul] at hcoeff
  have hq0 : (q : ℤ) ≠ 0 := by omega
  have hcoeff' : (q : ℤ) * (Divisor.different k (FunctionField k q)
        (IsFunctionField.ratFunc k)).coeff R =
      (q : ℤ) * ((((q - 1) * ((q + 1) / 2 + 1) : ℕ) : ℤ) *
        (WeilDivisor.ofPoint (inftyPlace k q hq hq_odd)).coeff R) := by
    have h1 : 1 ≤ q := by omega
    push_cast [h1] at hcoeff ⊢
    linear_combination hcoeff
  exact mul_left_cancel₀ hq0 hcoeff'

/-- **Canonical divisor of `dx`**: `div(dx) = (2g - 2) • P_∞`. -/
theorem weilDifferentialDivisor_dx (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q)
    [Fact (Irreducible (equationPolynomial k q))] :
    let _ := isSeparable_adjoin_genX k q hq hq_odd
    weilDifferentialDivisor (isFunctionField k q) (isIntegrallyClosedIn k q hq hq_odd)
        (weilDifferentialOfSeparating (isFunctionField k q) (transcendental_genX k q)).2
        (coe_weilDifferentialOfSeparating_ne_zero (isFunctionField k q) (transcendental_genX k q)) =
      (2 * (genus k (FunctionField k q) : ℤ) - 2) •
        WeilDivisor.ofPoint (inftyPlace k q hq hq_odd) := by
  have : IsGalois (RatFunc k) (FunctionField k q) := isGalois_ratFunc k q hq hq_odd
  have : Algebra.IsSeparable k⟮genX k q⟯ (FunctionField k q) :=
    isSeparable_adjoin_genX k q hq hq_odd
  have hdiv := weilDifferentialDivisor_weilDifferentialOfSeparating
    (isFunctionField k q) (isIntegrallyClosedIn k q hq hq_odd) (transcendental_genX k q)
  have hdiff_eq :
      (let _ := ratFuncAlgebraOfTranscendental (transcendental_genX k q)
       let _ := isScalarTower_ratFuncAlgebraOfTranscendental (transcendental_genX k q)
       let _ := isFunctionField_iff_functionField.mp (isFunctionField k q)
       let _ := isSeparable_ratFuncAlgebraOfTranscendental (transcendental_genX k q)
       Divisor.different k (FunctionField k q) (IsFunctionField.ratFunc k)) =
      Divisor.different k (FunctionField k q) (IsFunctionField.ratFunc k) :=
    different_ratFunc_eq_of_algebra_eq (ratFuncAlgebraOfTranscendental_genX_eq k q)
      (isScalarTower_ratFuncAlgebraOfTranscendental (transcendental_genX k q))
      (let _ := ratFuncAlgebraOfTranscendental (transcendental_genX k q)
       let _ := isScalarTower_ratFuncAlgebraOfTranscendental (transcendental_genX k q)
       isFunctionField_iff_functionField.mp (isFunctionField k q))
      (isSeparable_ratFuncAlgebraOfTranscendental (transcendental_genX k q))
      inferInstance inferInstance inferInstance
  rw [hdiff_eq, different_eq k q hq hq_odd] at hdiv
  have hpoles : Divisor.poles (isFunctionField k q) (Units.mk0 (genX k q) (genX_ne_zero k q)) =
      (q : ℤ) • WeilDivisor.ofPoint (inftyPlace k q hq hq_odd) :=
    Divisor.poles_eq_natCast_zsmul_ofPoint_of_ord_eq_neg (isFunctionField k q)
      (ord_inftyPlace_genX k q hq hq_odd) fun Q hQ ↦
        (Place.mem_integers_iff_ord_nonneg Q).mp
          (genX_mem_integers_of_ne_inftyPlace k q hq hq_odd hQ)
  rw [hpoles, smul_smul, ← add_smul] at hdiv
  dsimp only
  rw [hdiv]
  congr 1
  have hg := two_mul_genus_sub_two k q hq hq_odd
  rw [hg]
  obtain ⟨r, rfl⟩ := hq_odd
  have hsub : 2 * r + 1 - 1 = 2 * r := by omega
  have hhalf : (2 * r + 1 + 1) / 2 = r + 1 := by omega
  have hsq : (2 * r) ^ 2 / 2 = 2 * r ^ 2 := by
    rw [show (2 * r) ^ 2 = 2 * (2 * r ^ 2) by ring, Nat.mul_div_cancel_left _ (by omega)]
  rw [hsub, hhalf, hsq]
  push_cast
  ring

end CurveAPI

end CurveConstruction

end

end Papers.arxiv_2404_08132
