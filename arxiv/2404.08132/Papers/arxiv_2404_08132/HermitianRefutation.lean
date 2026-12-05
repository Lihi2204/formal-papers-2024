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

public import Papers.arxiv_2404_08132.RiemannRochBasis
public import TauCeti.FieldTheory.FunctionField.RiemannRoch.Uniqueness

import Mathlib.FieldTheory.Finite.GaloisField
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Principal

/-!
# Case-2 Refutation of Lemma 3.2, Theorem 3.3, and the Half-Bound Theorem

Standard-Lean-axioms refutation of Section 3 of `arXiv:2404.08132v1` (`access.tex`:
`Lemma 3.2` lines 175–181, `Theorem 3.3` lines 183–189, half-bound theorem lines 214–220;
broken downstream dependents `Theorem 4.2`, `Example 4.3`, `Example 4.4` are omitted):

* `not_theo33_general`, `not_thm214_general`: general-`q` disproofs at `m = (q ^ 2 - 1) / 2`.
* `not_theo33_q3_m2`, `not_theo33_q3_m4`, `not_theo33_q5_m12`, `not_theo33_q5_m18`: concrete
  counterexamples over `GaloisField 3 2` and `GaloisField 5 2`.
* `not_lemma32_q3_m2`, `not_lemma32_q3_m2_of_isRiemannRochDivisor`,
  `hermitianDual_agCode_q3_m2_ne_euclideanDual`, `hermitianDual_agCode_q3_m2_ne_goppaDiffCode`:
  disproofs of `Lemma 3.2` for all canonical divisors `W` and Euclidean dual comparisons.
* `nonvacuity_joint_refutation`: joint standing-hypothesis witness over `GaloisField 3 2`.

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2404_08132

noncomputable section

open Polynomial
open scoped IntermediateField
open TauCeti TauCeti.AlgebraicGeometry

/-! ### 1. Finite-field fiber sums and general-`q` refutation of Theorem 3.3 -/

section Theorem33Refutation

private lemma three_le_odd_q {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) : 3 ≤ q := by
  have := FiniteField.one_lt_of_natCard_eq_sq hq; obtain ⟨r, rfl⟩ := hq_odd; omega

private lemma natCast_q_eq_zero {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) : (q : k) = 0 := by
  let _ := Fintype.ofFinite k
  exact mul_self_eq_zero.mp (by
    rw [← sq, ← Nat.cast_pow, ← hq, Nat.card_eq_fintype_card, FiniteField.cast_card_eq_zero])

private lemma exists_nonzero_traceZero {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) : ∃ c₀ : traceZeroSubgroup k q hq, c₀.1 ≠ 0 := by
  classical
  let _ := Fintype.ofFinite k; have h3 := three_le_odd_q hq hq_odd
  have hcard : 1 < Fintype.card (traceZeroSubgroup k q hq) := by
    rw [← Nat.card_eq_fintype_card, natCard_traceZeroSubgroup k q hq hq_odd]; omega
  obtain ⟨x, y, hxy⟩ := Fintype.one_lt_card_iff.mp hcard
  by_cases hx : x.1 = 0
  · exact ⟨y, fun hy ↦ hxy (Subtype.ext (hx.trans hy.symm))⟩
  · exact ⟨x, hx⟩

private lemma exists_pow_succ_ne_of_card_gt {k : Type*} [Field k] {P : k → Prop}
    [Fintype {x : k // P x}] {d : ℕ} (hd1 : 1 ≤ d) (hcard : d + 1 < Fintype.card {x : k // P x}) :
    ∃ w : {x : k // P x}, w.1 ≠ 0 ∧ w.1 ^ (d + 1) ≠ w.1 := by
  classical
  by_contra hnot; push Not at hnot
  let p : k[X] := X ^ (d + 1) - X
  have hp0 : p ≠ 0 := fun h ↦ by
    simpa [p, show d ≠ 0 by omega] using congrArg (fun f : k[X] ↦ f.coeff 1) h
  have h1 : Fintype.card {x : k // P x} ≤ p.roots.toFinset.card := by
    rw [← Finset.card_univ, ← Finset.card_image_of_injective _ Subtype.val_injective]
    refine Finset.card_le_card fun _ ha ↦ ?_
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ha
    rw [Multiset.mem_toFinset, mem_roots hp0, IsRoot.def, eval_sub, eval_X_pow, eval_X, sub_eq_zero]
    by_cases hx0 : x.1 = 0
    · simp [hx0, zero_pow (by omega : d + 1 ≠ 0)]
    · exact hnot x hx0
  have h4 := (Multiset.toFinset_card_le p.roots).trans (Polynomial.card_roots' p)
  have hdeg : p.natDegree ≤ d + 1 :=
    (natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le _) (natDegree_X_le.trans (by omega)))
  omega

private lemma sum_subtype_pow_eq_zero {k : Type*} [Field k] {P : k → Prop} [Fintype {x : k // P x}]
    (w : {x : k // P x}) (hw0 : w.1 ≠ 0) (hmul : ∀ x : {x : k // P x}, P (w.1 * x.1))
    {t : ℕ} (hwt : w.1 ^ t ≠ 1) : ∑ x : {x : k // P x}, x.1 ^ t = 0 := by
  let mulW : {x : k // P x} → {x : k // P x} := fun x ↦ ⟨w.1 * x.1, hmul x⟩
  let eW := Equiv.ofBijective mulW ((Fintype.bijective_iff_injective_and_card mulW).mpr
    ⟨fun _ _ h ↦ Subtype.ext (mul_left_cancel₀ hw0 (congrArg Subtype.val h)), rfl⟩)
  have hsum : w.1 ^ t * ∑ x : {x : k // P x}, x.1 ^ t = ∑ x : {x : k // P x}, x.1 ^ t := by
    rw [Finset.mul_sum, ← Fintype.sum_equiv eW (fun x ↦ (eW x).1 ^ t) (fun x ↦ x.1 ^ t)
      fun _ ↦ rfl]
    exact Finset.sum_congr rfl fun x _ ↦ by simp [eW, mulW, mul_pow]
  exact (mul_eq_zero.mp (by linear_combination hsum :
    (w.1 ^ t - 1) * ∑ x : {x : k // P x}, x.1 ^ t = 0)).resolve_left (sub_ne_zero.mpr hwt)

private def affineFiberBase (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) (a : {a : k // a ^ ((q ^ 2 + 1) / 2) = a}) : k :=
  ((exists_affinePoint_snd_iff k q hq hq_odd).mpr a.2).choose

private lemma affineFiberBase_spec {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) (a : {a : k // a ^ ((q ^ 2 + 1) / 2) = a}) :
    (affineFiberBase k q hq hq_odd a) ^ q + affineFiberBase k q hq hq_odd a = a.1 ^ ((q + 1) / 2) :=
  ((exists_affinePoint_snd_iff k q hq hq_odd).mpr a.2).choose_spec

private def affinePointProdEquiv (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) :
    {a : k // a ^ ((q ^ 2 + 1) / 2) = a} × traceZeroSubgroup k q hq ≃ AffinePoint k q where
  toFun := fun ⟨a', c⟩ ↦ ⟨(a'.1, affineFiberBase k q hq hq_odd a' + c.1), by
    have hadd := map_add (FiniteField.qFrobeniusEquiv k q hq)
      (affineFiberBase k q hq hq_odd a') c.1
    simp only [FiniteField.qFrobeniusEquiv_apply] at hadd
    rw [hadd]
    linear_combination affineFiberBase_spec hq hq_odd a' + (mem_traceZeroSubgroup_iff hq).mp c.2⟩
  invFun := fun pt ↦
    let a' : {a : k // a ^ ((q ^ 2 + 1) / 2) = a} :=
      ⟨pt.1.1, (exists_affinePoint_snd_iff k q hq hq_odd).mp ⟨pt.1.2, pt.2⟩⟩
    ⟨a', ⟨pt.1.2 - affineFiberBase k q hq hq_odd a', by
      rw [mem_traceZeroSubgroup_iff]
      have hsub := map_sub (FiniteField.qFrobeniusEquiv k q hq) pt.1.2
        (affineFiberBase k q hq hq_odd a')
      simp only [FiniteField.qFrobeniusEquiv_apply] at hsub
      rw [hsub]; linear_combination pt.2 - affineFiberBase_spec hq hq_odd a'⟩⟩
  left_inv := fun ⟨_, _⟩ ↦ Prod.ext (Subtype.ext rfl) (Subtype.ext (by simp))
  right_inv := fun _ ↦ Subtype.ext <| Prod.ext rfl (by simp)

private def fixedFrobeniusEquivTraceZero {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) [Fintype {u : k // u ^ q = u}]
    (c₀ : traceZeroSubgroup k q hq) (hc₀ : c₀.1 ≠ 0) :
    {u : k // u ^ q = u} ≃ traceZeroSubgroup k q hq := by
  classical
  let _ := Fintype.ofFinite k
  let f : {u : k // u ^ q = u} → traceZeroSubgroup k q hq := fun u ↦ ⟨c₀.1 * u.1, by
    rw [mem_traceZeroSubgroup_iff, mul_pow, u.2, ← add_mul, (mem_traceZeroSubgroup_iff hq).mp c₀.2,
      zero_mul]⟩
  exact Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun _ _ h ↦ Subtype.ext (mul_left_cancel₀ hc₀ (congrArg Subtype.val h)), by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        natCard_fixed_qFrobenius k q hq, natCard_traceZeroSubgroup k q hq hq_odd]⟩)

private lemma sum_fixed_qFrobenius_pow_q_sub_one {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) [Fintype {u : k // u ^ q = u}] :
    ∑ u : {u : k // u ^ q = u}, u.1 ^ (q - 1) = -1 := by
  classical
  have h3 := three_le_odd_q hq hq_odd
  let z0 : {u : k // u ^ q = u} := ⟨0, zero_pow (by omega)⟩
  have hterm : ∀ u ∈ Finset.univ.erase z0, u.1 ^ (q - 1) = (1 : k) := fun u hu ↦
    mul_right_cancel₀ (fun h ↦ (Finset.mem_erase.mp hu).1 (Subtype.ext h))
      (by rw [← pow_succ, Nat.sub_add_cancel (by omega), u.2, one_mul])
  rw [← Finset.add_sum_erase Finset.univ (fun u : {u : k // u ^ q = u} ↦ u.1 ^ (q - 1))
    (Finset.mem_univ z0), Finset.sum_congr rfl hterm, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ z0), Finset.card_univ,
    ← Nat.card_eq_fintype_card, natCard_fixed_qFrobenius k q hq, nsmul_eq_mul, mul_one]
  change (0 : k) ^ (q - 1) + ((q - 1 : ℕ) : k) = -1
  rw [zero_pow (by omega), zero_add, Nat.cast_sub (by omega : 1 ≤ q), natCast_q_eq_zero hq,
    Nat.cast_one, zero_sub]

private lemma sum_traceZero_add_pow_q_sub_one {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) (b : k) :
    ∑ c : traceZeroSubgroup k q hq, (b + c.1) ^ (q - 1) = 1 := by
  classical
  let _ : Fintype {u : k // u ^ q = u} := Fintype.ofFinite _
  have h3 := three_le_odd_q hq hq_odd
  have hcardF : Fintype.card {u : k // u ^ q = u} = q := by
    rw [← Nat.card_eq_fintype_card, natCard_fixed_qFrobenius k q hq]
  obtain ⟨c₀, hc₀⟩ := exists_nonzero_traceZero hq hq_odd
  let e := fixedFrobeniusEquivTraceZero hq hq_odd c₀ hc₀
  have hc₀_pow : c₀.1 ^ (q - 1) = -1 := mul_right_cancel₀ hc₀ <| by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    linear_combination (mem_traceZeroSubgroup_iff hq).mp c₀.2
  rw [← Fintype.sum_equiv e (fun u ↦ (b + (e u).1) ^ (q - 1)) _ fun _ ↦ rfl]
  have hterm (u : {u : k // u ^ q = u}) : (b + (e u).1) ^ (q - 1) = ∑ t ∈ Finset.range q,
      b ^ t * c₀.1 ^ (q - 1 - t) * (((q - 1).choose t : ℕ) : k) * u.1 ^ (q - 1 - t) := by
    change (b + c₀.1 * u.1) ^ (q - 1) = _; rw [add_pow, show (q - 1) + 1 = q by omega]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [mul_pow]; ring
  rw [Finset.sum_congr rfl fun u _ ↦ hterm u, Finset.sum_comm, Finset.sum_eq_single 0]
  · simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
      ← Finset.mul_sum, sum_fixed_qFrobenius_pow_q_sub_one hq hq_odd, hc₀_pow]; ring
  · intro t ht ht0; rw [Finset.mem_range] at ht; rw [← Finset.mul_sum]
    by_cases hlast : t = q - 1
    · subst hlast
      simp [show (Fintype.card {u : k // u ^ q = u} : k) = 0 by rw [hcardF, natCast_q_eq_zero hq]]
    · obtain ⟨w, hw0, hwt⟩ := exists_pow_succ_ne_of_card_gt
        (by omega : 1 ≤ q - 1 - t) (by omega : q - 1 - t + 1 < Fintype.card {u : k // u ^ q = u})
      rw [sum_subtype_pow_eq_zero w hw0 (fun u ↦ by rw [mul_pow, w.2, u.2])
        (fun h ↦ hwt (by rw [pow_succ, h, one_mul])), mul_zero]
  · exact fun h0 ↦ absurd (Finset.mem_range.mpr (by omega)) h0

private lemma sum_affinePoint_snd_pow_q_sub_one {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) :
    ∑ pt : AffinePoint k q, pt.1.2 ^ (q - 1) = (((q ^ 2 + 1) / 2 : ℕ) : k) := by
  classical
  let _ := Fintype.ofFinite k
  rw [← Fintype.sum_equiv (affinePointProdEquiv k q hq hq_odd)
    (fun ⟨a, c⟩ ↦ (affineFiberBase k q hq hq_odd a + c.1) ^ (q - 1))
    (fun pt ↦ pt.1.2 ^ (q - 1)) fun _ ↦ rfl, Fintype.sum_prod_type]
  simp_rw [sum_traceZero_add_pow_q_sub_one hq hq_odd, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, ← Nat.card_eq_fintype_card, natCard_affineBase_eq k q hq hq_odd]

private lemma goppaEvalLinearMap_monomialFn {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) [Fact (Irreducible (equationPolynomial k q))]
    {m : ℤ} (p : ℕ × ℕ) (hp : ((p.1 * q + p.2 * ((q + 1) / 2) : ℕ) : ℤ) ≤ m)
    (pt : AffinePoint k q) :
    Divisor.goppaEvalLinearMap (degree_affinePlace k q hq hq_odd)
      (coeff_zsmul_inftyPlace_affinePlace k q hq hq_odd m)
      ⟨monomialFn k q p, monomialFn_mem_riemannRochSpace k q hq hq_odd hp⟩ pt =
      pt.1.1 ^ p.1 * pt.1.2 ^ p.2 := by
  rw [Divisor.goppaEvalLinearMap_apply]
  have hP := affinePlace_ne_inftyPlace k q hq hq_odd pt
  have hsub : (⟨monomialFn k q p, Divisor.mem_integers_of_mem_riemannRochSpace
      (coeff_zsmul_inftyPlace_affinePlace k q hq hq_odd m pt)
      (monomialFn_mem_riemannRochSpace k q hq hq_odd hp)⟩ :
      (affinePlace k q hq hq_odd pt).integers) =
      ⟨genX k q, genX_mem_integers_of_ne_inftyPlace k q hq hq_odd hP⟩ ^ p.1 *
        ⟨genY k q, genY_mem_integers_of_ne_inftyPlace k q hq hq_odd hP⟩ ^ p.2 :=
    Subtype.ext (monomialFn_def k q p)
  rw [hsub, map_mul, map_pow, map_pow, evalAtRational_genX_affinePlace,
    evalAtRational_genY_affinePlace]

private lemma agCode_mono {k : Type*} [Field k] [Finite k] {q : ℕ}
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) [Fact (Irreducible (equationPolynomial k q))]
    {m₁ m₂ : ℤ} (hm : m₁ ≤ m₂) : agCode k q hq hq_odd m₁ ≤ agCode k q hq hq_odd m₂ := by
  intro c hc; obtain ⟨f, rfl⟩ := (mem_agCode_iff hq).mp hc
  exact (mem_agCode_iff hq).mpr ⟨⟨f.1, riemannRochSpace_mono
    (zsmul_le_zsmul_left (WeilDivisor.ofPoint_nonneg _) hm) f.2⟩,
    funext fun _ ↦ by simp only [Divisor.goppaEvalLinearMap_apply]⟩

/-- **Case-2 refutation of `Theorem 3.3` (`\label{theo33}`, `access.tex:183-189`)**:
for every odd prime power `q ≥ 3` and every finite field `k` of order `q ^ 2`, taking
`m = (q ^ 2 - 1) / 2` satisfies `0 < m`, `2 * m ≤ n_aff + 2g - 2`, and
`2 * m ≤ n_rat + 2g - 2`, yet `agCode k q hq hq_odd m` is not Hermitian self-orthogonal. -/
theorem not_theo33_general (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) [Fact (Irreducible (equationPolynomial k q))] :
    let m : ℤ := (((q ^ 2 - 1) / 2 : ℕ) : ℤ)
    let n_aff : ℕ := (q ^ 3 + q) / 2
    0 < m ∧
      2 * m ≤ (n_aff : ℤ) + 2 * (genus k (FunctionField k q) : ℤ) - 2 ∧
      2 * m ≤ (Nat.card {P : Place k (FunctionField k q) // P.degree = 1} : ℤ) +
        2 * (genus k (FunctionField k q) : ℤ) - 2 ∧
      ¬ Submodule.IsHermitianSelfOrthogonal q hq (agCode k q hq hq_odd m) := by
  intro m n_aff
  have hodd := hq_odd; obtain ⟨r, rfl⟩ := hq_odd
  have hr : 1 ≤ r := by have := three_le_odd_q hq hodd; omega
  have hm_div : ((2 * r + 1) ^ 2 - 1) / 2 = 2 * r ^ 2 + 2 * r := by
    rw [show (2 * r + 1) ^ 2 - 1 = 2 * (2 * r ^ 2 + 2 * r) by
        zify [show 1 ≤ (2 * r + 1) ^ 2 by nlinarith]; ring, Nat.mul_div_cancel_left _ (by decide)]
  have hnaff_div : ((2 * r + 1) ^ 3 + (2 * r + 1)) / 2 = 4 * r ^ 3 + 6 * r ^ 2 + 4 * r + 1 := by
    rw [show (2 * r + 1) ^ 3 + (2 * r + 1) = 2 * (4 * r ^ 3 + 6 * r ^ 2 + 4 * r + 1) by ring,
      Nat.mul_div_cancel_left _ (by decide)]
  have hg_eq : genus k (FunctionField k (2 * r + 1)) = r ^ 2 := by
    rw [genus_eq k (2 * r + 1) hq hodd, show 2 * r + 1 - 1 = 2 * r by omega,
      show (2 * r) ^ 2 = 4 * r ^ 2 by ring, Nat.mul_div_cancel_left _ (by decide)]
  have hm_pos : 0 < m := by
    dsimp only [m]; rw [hm_div]; exact_mod_cast (by nlinarith : 0 < 2 * r ^ 2 + 2 * r)
  have haff1 : 2 * m ≤ (n_aff : ℤ) + 2 * (genus k (FunctionField k (2 * r + 1)) : ℤ) - 2 := by
    dsimp only [m, n_aff]; rw [hm_div, hnaff_div, hg_eq]; push_cast; nlinarith
  refine ⟨hm_pos, haff1, ?_, fun hSO ↦ ?_⟩
  · rw [natCard_degree_one_places k (2 * r + 1) hq hodd,
      show ((2 * r + 1) ^ 3 + (2 * r + 1) + 2) / 2 = n_aff + 1 from by dsimp only [n_aff]; omega]
    push_cast; linarith
  · have hm0 : ((0 * (2 * r + 1) + 0 * ((2 * r + 1 + 1) / 2) : ℕ) : ℤ) ≤ m := by
      simpa using hm_pos.le
    have hmY : ((0 * (2 * r + 1) + (2 * r + 1 - 1) * ((2 * r + 1 + 1) / 2) : ℕ) : ℤ) ≤ m := by
      dsimp only [m]; rw [zero_mul, zero_add, show 2 * r + 1 - 1 = 2 * r by omega,
        show (2 * r + 1 + 1) / 2 = r + 1 by omega, hm_div,
        show 2 * r * (r + 1) = 2 * r ^ 2 + 2 * r by ring]
    let evalM := Divisor.goppaEvalLinearMap (degree_affinePlace k (2 * r + 1) hq hodd)
      (coeff_zsmul_inftyPlace_affinePlace k (2 * r + 1) hq hodd m)
    let c₁ := evalM ⟨monomialFn k (2 * r + 1) (0, 0),
      monomialFn_mem_riemannRochSpace k (2 * r + 1) hq hodd hm0⟩
    let c₂ := evalM ⟨monomialFn k (2 * r + 1) (0, 2 * r + 1 - 1),
      monomialFn_mem_riemannRochSpace k (2 * r + 1) hq hodd hmY⟩
    have hinner0 := (Submodule.isHermitianSelfOrthogonal_iff hq).mp hSO c₁
      ((mem_agCode_iff hq).mpr ⟨_, rfl⟩) c₂ ((mem_agCode_iff hq).mpr ⟨_, rfl⟩)
    have hsum : CodingTheory.hermitianInner (2 * r + 1) c₁ c₂ =
        ((((2 * r + 1) ^ 2 + 1) / 2 : ℕ) : k) := by
      rw [CodingTheory.hermitianInner_def]
      simp_rw [show ∀ pt, c₁ pt = 1 from fun pt ↦ by
          dsimp only [c₁, evalM]; rw [goppaEvalLinearMap_monomialFn hq hodd _ hm0 pt]; simp,
        show ∀ pt, c₂ pt = pt.1.2 ^ (2 * r + 1 - 1) from fun pt ↦ by
          dsimp only [c₂, evalM]; rw [goppaEvalLinearMap_monomialFn hq hodd _ hmY pt]; simp,
        one_pow, one_mul]
      exact sum_affinePoint_snd_pow_q_sub_one hq hodd
    have h0 : (((2 * r + 1) ^ 2 + 1 : ℕ) : k) = 0 := by
      rw [show (2 * r + 1) ^ 2 + 1 = 2 * (((2 * r + 1) ^ 2 + 1) / 2) from
          (Nat.mul_div_cancel' ⟨2 * r ^ 2 + 2 * r + 1, by ring⟩).symm,
        Nat.cast_mul, hsum.symm.trans hinner0, mul_zero]
    rw [Nat.cast_add, Nat.cast_pow, natCast_q_eq_zero hq, zero_pow two_ne_zero, zero_add,
      Nat.cast_one] at h0
    exact one_ne_zero h0

/-- **Case-2 refutation of the rational half-bound theorem (`access.tex:214-220`)**:
for every odd prime power `q ≥ 3` and every finite field `k` of order `q ^ 2`, taking
`m = (q ^ 2 - 1) / 2` satisfies `0 < m`, `m ≤ (n_aff + 2g - 2) / 2` in `ℚ`, and
`m ≤ (n_rat + 2g - 2) / 2` in `ℚ`, yet `agCode k q hq hq_odd m` is not Hermitian
self-orthogonal. -/
theorem not_thm214_general (k : Type*) [Field k] [Finite k] (q : ℕ)
    (hq : Nat.card k = q ^ 2) (hq_odd : Odd q) [Fact (Irreducible (equationPolynomial k q))] :
    let m : ℤ := (((q ^ 2 - 1) / 2 : ℕ) : ℤ)
    let n_aff : ℕ := (q ^ 3 + q) / 2
    0 < m ∧
      (m : ℚ) ≤ ((n_aff : ℚ) + 2 * (genus k (FunctionField k q) : ℚ) - 2) / 2 ∧
      (m : ℚ) ≤ ((Nat.card {P : Place k (FunctionField k q) // P.degree = 1} : ℚ) +
        2 * (genus k (FunctionField k q) : ℚ) - 2) / 2 ∧
      ¬ Submodule.IsHermitianSelfOrthogonal q hq (agCode k q hq hq_odd m) := by
  obtain ⟨hm, haff, hrat, hnot⟩ := not_theo33_general k q hq hq_odd
  refine ⟨hm, ?_, ?_, hnot⟩
  · rw [le_div_iff₀ (by norm_num), mul_comm]; exact_mod_cast haff
  · rw [le_div_iff₀ (by norm_num), mul_comm]; exact_mod_cast hrat

private lemma sum_traceZero_add_q3_eq_zero {k : Type*} [Field k] [Finite k]
    (hq : Nat.card k = 3 ^ 2) (hodd : Odd 3) (b : k) :
    ∑ c : traceZeroSubgroup k 3 hq, (b + c.1) = 0 := by
  have h3 : (3 : k) = 0 := by simpa using natCast_q_eq_zero hq
  have hneg : ∑ c : traceZeroSubgroup k 3 hq, c.1 = ∑ c : traceZeroSubgroup k 3 hq, (-c).1 :=
    (Fintype.sum_equiv (Equiv.neg (traceZeroSubgroup k 3 hq)) _ _ fun _ ↦ rfl).symm
  simp only [AddSubgroup.coe_neg, Finset.sum_neg_distrib] at hneg
  have hsum0 : ∑ c : traceZeroSubgroup k 3 hq, c.1 = 0 :=
    (mul_eq_zero.mp (by linear_combination hneg :
      (2 : k) * ∑ c : traceZeroSubgroup k 3 hq, c.1 = 0)).resolve_left
      fun h20 ↦ one_ne_zero (by linear_combination h3 - h20)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, natCard_traceZeroSubgroup k 3 hq hodd, hsum0, add_zero,
    Nat.cast_ofNat, h3, zero_mul]

private lemma sum_traceZero_add_q3_sq_eq_one {k : Type*} [Field k] [Finite k]
    (hq : Nat.card k = 3 ^ 2) (hodd : Odd 3) (b : k) :
    ∑ c : traceZeroSubgroup k 3 hq, (b + c.1) ^ 2 = 1 := by
  simpa [show 3 - 1 = 2 by decide] using sum_traceZero_add_pow_q_sub_one hq hodd b

private def ev1Q3 {k : Type*} [Field k] [Finite k] (hq : Nat.card k = 3 ^ 2) (hodd : Odd 3)
    [Fact (Irreducible (equationPolynomial k 3))] : AffinePoint k 3 → k :=
  Divisor.goppaEvalLinearMap (degree_affinePlace k 3 hq hodd)
    (coeff_zsmul_inftyPlace_affinePlace k 3 hq hodd 2)
    ⟨monomialFn k 3 (0, 0), monomialFn_mem_riemannRochSpace k 3 hq hodd (by decide)⟩

private def evYQ3 {k : Type*} [Field k] [Finite k] (hq : Nat.card k = 3 ^ 2) (hodd : Odd 3)
    [Fact (Irreducible (equationPolynomial k 3))] : AffinePoint k 3 → k :=
  Divisor.goppaEvalLinearMap (degree_affinePlace k 3 hq hodd)
    (coeff_zsmul_inftyPlace_affinePlace k 3 hq hodd 2)
    ⟨monomialFn k 3 (0, 1), monomialFn_mem_riemannRochSpace k 3 hq hodd (by decide)⟩

private lemma ev1Q3_apply {k : Type*} [Field k] [Finite k] (hq : Nat.card k = 3 ^ 2)
    (hodd : Odd 3) [Fact (Irreducible (equationPolynomial k 3))] (pt : AffinePoint k 3) :
    ev1Q3 hq hodd pt = 1 := by
  dsimp only [ev1Q3]; rw [goppaEvalLinearMap_monomialFn hq hodd (0, 0) (by decide) pt]; simp

private lemma evYQ3_apply {k : Type*} [Field k] [Finite k] (hq : Nat.card k = 3 ^ 2)
    (hodd : Odd 3) [Fact (Irreducible (equationPolynomial k 3))] (pt : AffinePoint k 3) :
    evYQ3 hq hodd pt = pt.1.2 := by
  dsimp only [evYQ3]; rw [goppaEvalLinearMap_monomialFn hq hodd (0, 1) (by decide) pt]; simp

private lemma hermitianInner_evY_self_q3 {k : Type*} [Field k] [Finite k]
    (hq : Nat.card k = 3 ^ 2) (hodd : Odd 3) [Fact (Irreducible (equationPolynomial k 3))] :
    CodingTheory.hermitianInner 3 (evYQ3 hq hodd) (evYQ3 hq hodd) = 1 := by
  classical
  let _ := Fintype.ofFinite k
  have h3 : (3 : k) = 0 := by simpa using natCast_q_eq_zero hq
  rw [CodingTheory.hermitianInner_def]; simp_rw [evYQ3_apply hq hodd]
  simp_rw [show ∀ pt : AffinePoint k 3, pt.1.2 ^ 3 * pt.1.2 = pt.1.1 ^ 2 * pt.1.2 - pt.1.2 ^ 2
    from fun pt ↦ by linear_combination pt.1.2 * (by simpa using pt.2 :
      pt.1.2 ^ 3 + pt.1.2 = pt.1.1 ^ 2)]
  rw [← Fintype.sum_equiv (affinePointProdEquiv k 3 hq hodd)
    (fun ⟨a, c⟩ ↦ a.1 ^ 2 * (affineFiberBase k 3 hq hodd a + c.1) -
      (affineFiberBase k 3 hq hodd a + c.1) ^ 2)
    (fun pt ↦ pt.1.1 ^ 2 * pt.1.2 - pt.1.2 ^ 2) fun _ ↦ rfl, Fintype.sum_prod_type]
  have hfib (a : {a : k // a ^ ((3 ^ 2 + 1) / 2) = a}) :
      ∑ c : traceZeroSubgroup k 3 hq, (a.1 ^ 2 * (affineFiberBase k 3 hq hodd a + c.1) -
        (affineFiberBase k 3 hq hodd a + c.1) ^ 2) = -1 := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_traceZero_add_q3_eq_zero hq hodd,
      sum_traceZero_add_q3_sq_eq_one hq hodd, mul_zero, zero_sub]
  rw [Finset.sum_congr rfl fun a _ ↦ hfib a, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, natCard_affineBase_eq k 3 hq hodd,
    show (3 ^ 2 + 1) / 2 = 5 by decide]
  linear_combination -2 * h3

/-- **Concrete `q = 3, m = 2` refutation of `Theorem 3.3`**: over `k = GaloisField 3 2`, `m = 2`
satisfies `0 < 2` and `2 * 2 ≤ n_aff + 2g - 2` (and `≤ n_rat + 2g - 2`), yet
`<ev(y), ev(y)>_H = 1 ≠ 0`, so `agCode k 3 hq hodd 2` is not Hermitian self-orthogonal. -/
theorem not_theo33_q3_m2 :
    have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let k := GaloisField 3 2
    have hq : Nat.card k = 3 ^ 2 := GaloisField.card 3 2 (by decide)
    have hodd : Odd 3 := by decide
    let _ : Fact (Irreducible (equationPolynomial k 3)) := factIrreducible hq hodd
    let evY := Divisor.goppaEvalLinearMap (degree_affinePlace k 3 hq hodd)
      (coeff_zsmul_inftyPlace_affinePlace k 3 hq hodd 2)
      ⟨genY k 3, by
        simpa [monomialFn_def] using
          monomialFn_mem_riemannRochSpace k 3 hq hodd (m := (2 : ℤ)) (p := (0, 1)) (by decide)⟩
    (0 : ℤ) < 2 ∧
      2 * (2 : ℤ) ≤ (Nat.card (AffinePoint k 3) : ℤ) + 2 * (genus k (FunctionField k 3) : ℤ) -
        2 ∧
      2 * (2 : ℤ) ≤ (Nat.card {P : Place k (FunctionField k 3) // P.degree = 1} : ℤ) +
        2 * (genus k (FunctionField k 3) : ℤ) - 2 ∧
      CodingTheory.hermitianInner 3 evY evY = 1 ∧
      ¬ Submodule.IsHermitianSelfOrthogonal 3 hq (agCode k 3 hq hodd 2) := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let hq : Nat.card (GaloisField 3 2) = 3 ^ 2 := GaloisField.card 3 2 (by decide)
  let _ : Fact (Irreducible (equationPolynomial (GaloisField 3 2) 3)) :=
    factIrreducible hq ⟨1, rfl⟩
  have hinner := hermitianInner_evY_self_q3 hq ⟨1, rfl⟩
  have hev_eq : ∀ hY_mem, Divisor.goppaEvalLinearMap
      (degree_affinePlace (GaloisField 3 2) 3 hq ⟨1, rfl⟩)
      (coeff_zsmul_inftyPlace_affinePlace (GaloisField 3 2) 3 hq ⟨1, rfl⟩ 2)
      ⟨genY (GaloisField 3 2) 3, hY_mem⟩ = evYQ3 hq ⟨1, rfl⟩ := fun _ ↦ by
    dsimp only [evYQ3]; congr 1; exact Subtype.ext (by simp [monomialFn_def])
  refine ⟨by decide, ?_, ?_, by rw [hev_eq _]; exact hinner, fun hSO ↦ ?_⟩
  · rw [natCard_affinePoint_eq _ 3 hq ⟨1, rfl⟩, genus_eq _ 3 hq ⟨1, rfl⟩]; decide
  · rw [natCard_degree_one_places _ 3 hq ⟨1, rfl⟩, genus_eq _ 3 hq ⟨1, rfl⟩]; decide
  · have hmem : evYQ3 hq ⟨1, rfl⟩ ∈ agCode (GaloisField 3 2) 3 hq ⟨1, rfl⟩ 2 :=
      (mem_agCode_iff hq).mpr ⟨_, rfl⟩
    have h0 := (Submodule.isHermitianSelfOrthogonal_iff hq).mp hSO _ hmem _ hmem
    rw [hinner] at h0; exact one_ne_zero h0

/-- **Concrete `q = 3, m = 4` (`Example 4.3` parameter) refutation of `Theorem 3.3`**:
over `k = GaloisField 3 2`, `m = 4` satisfies `0 < 4` and `2 * 4 ≤ n_aff + 2g - 2`
(and `≤ n_rat + 2g - 2`), yet `agCode k 3 hq hodd 4` is not Hermitian self-orthogonal. -/
theorem not_theo33_q3_m4 :
    have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hq : Nat.card (GaloisField 3 2) = 3 ^ 2 := GaloisField.card 3 2 (by decide)
    have hodd : Odd 3 := ⟨1, rfl⟩
    let _ : Fact (Irreducible (equationPolynomial (GaloisField 3 2) 3)) := factIrreducible hq hodd
    (0 : ℤ) < 4 ∧
      2 * (4 : ℤ) ≤ (Nat.card (AffinePoint (GaloisField 3 2) 3) : ℤ) +
        2 * (genus (GaloisField 3 2) (FunctionField (GaloisField 3 2) 3) : ℤ) - 2 ∧
      2 * (4 : ℤ) ≤ (Nat.card {P : Place (GaloisField 3 2)
        (FunctionField (GaloisField 3 2) 3) // P.degree = 1} : ℤ) +
        2 * (genus (GaloisField 3 2) (FunctionField (GaloisField 3 2) 3) : ℤ) - 2 ∧
      ¬ Submodule.IsHermitianSelfOrthogonal 3 hq (agCode (GaloisField 3 2) 3 hq hodd 4) := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let hq : Nat.card (GaloisField 3 2) = 3 ^ 2 := GaloisField.card 3 2 (by decide)
  let _ : Fact (Irreducible (equationPolynomial (GaloisField 3 2) 3)) :=
    factIrreducible hq ⟨1, rfl⟩
  simpa only [show (((3 ^ 2 - 1) / 2 : ℕ) : ℤ) = 4 by decide,
    natCard_affinePoint_eq (GaloisField 3 2) 3 hq ⟨1, rfl⟩,
    show ((3 ^ 3 + 3) / 2 : ℕ) = 15 by decide] using
    not_theo33_general (GaloisField 3 2) 3 hq ⟨1, rfl⟩

/-- **Concrete `q = 5, m = 12` refutation of `Theorem 3.3`**: over `k = GaloisField 5 2`,
`m = 12 = (5 ^ 2 - 1) / 2` satisfies `0 < 12` and `2 * 12 ≤ n_aff + 2g - 2`
(and `≤ n_rat + 2g - 2`), yet `agCode k 5 hq hodd 12` is not Hermitian self-orthogonal. -/
theorem not_theo33_q5_m12 :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let k := GaloisField 5 2
    have hq : Nat.card k = 5 ^ 2 := GaloisField.card 5 2 (by decide)
    have hodd : Odd 5 := by decide
    let _ : Fact (Irreducible (equationPolynomial k 5)) := factIrreducible hq hodd
    (0 : ℤ) < 12 ∧
      2 * (12 : ℤ) ≤ (Nat.card (AffinePoint k 5) : ℤ) +
        2 * (genus k (FunctionField k 5) : ℤ) - 2 ∧
      2 * (12 : ℤ) ≤ (Nat.card {P : Place k (FunctionField k 5) // P.degree = 1} : ℤ) +
        2 * (genus k (FunctionField k 5) : ℤ) - 2 ∧
      ¬ Submodule.IsHermitianSelfOrthogonal 5 hq (agCode k 5 hq hodd 12) := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let hq : Nat.card (GaloisField 5 2) = 5 ^ 2 := GaloisField.card 5 2 (by decide)
  let _ : Fact (Irreducible (equationPolynomial (GaloisField 5 2) 5)) :=
    factIrreducible hq ⟨2, rfl⟩
  simpa only [show (((5 ^ 2 - 1) / 2 : ℕ) : ℤ) = 12 by decide,
    natCard_affinePoint_eq (GaloisField 5 2) 5 hq ⟨2, rfl⟩,
    show ((5 ^ 3 + 5) / 2 : ℕ) = 65 by decide] using
    not_theo33_general (GaloisField 5 2) 5 hq ⟨2, rfl⟩

/-- **Concrete `q = 5, m = 18` (`Example 4.4` parameter) refutation of `Theorem 3.3`**:
over `k = GaloisField 5 2`, `m = 18` satisfies `0 < 18` and `2 * 18 ≤ n_aff + 2g - 2`
(and `≤ n_rat + 2g - 2`), yet `agCode k 5 hq hodd 18` is not Hermitian self-orthogonal
(by monotonicity from `m = 12`). -/
theorem not_theo33_q5_m18 :
    have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    have hq : Nat.card (GaloisField 5 2) = 5 ^ 2 := GaloisField.card 5 2 (by decide)
    have hodd : Odd 5 := ⟨2, rfl⟩
    let _ : Fact (Irreducible (equationPolynomial (GaloisField 5 2) 5)) := factIrreducible hq hodd
    (0 : ℤ) < 18 ∧
      2 * (18 : ℤ) ≤ (Nat.card (AffinePoint (GaloisField 5 2) 5) : ℤ) +
        2 * (genus (GaloisField 5 2) (FunctionField (GaloisField 5 2) 5) : ℤ) - 2 ∧
      2 * (18 : ℤ) ≤ (Nat.card {P : Place (GaloisField 5 2)
        (FunctionField (GaloisField 5 2) 5) // P.degree = 1} : ℤ) +
        2 * (genus (GaloisField 5 2) (FunctionField (GaloisField 5 2) 5) : ℤ) - 2 ∧
      ¬ Submodule.IsHermitianSelfOrthogonal 5 hq (agCode (GaloisField 5 2) 5 hq hodd 18) := by
  have _ : Fact (Nat.Prime 5) := ⟨by decide⟩
  let hq : Nat.card (GaloisField 5 2) = 5 ^ 2 := GaloisField.card 5 2 (by decide)
  let _ : Fact (Irreducible (equationPolynomial (GaloisField 5 2) 5)) :=
    factIrreducible hq ⟨2, rfl⟩
  have h12 := not_theo33_q5_m12
  refine ⟨by decide, ?_, ?_, fun hSO ↦ h12.2.2.2 (hSO.mono (agCode_mono hq ⟨2, rfl⟩ (by decide)))⟩
  · rw [natCard_affinePoint_eq _ 5 hq ⟨2, rfl⟩, genus_eq _ 5 hq ⟨2, rfl⟩]; decide
  · rw [natCard_degree_one_places _ 5 hq ⟨2, rfl⟩, genus_eq _ 5 hq ⟨2, rfl⟩]; decide

end Theorem33Refutation

/-! ### 2. Orthogonality at `q = 3, m = 13` and refutation of Lemma 3.2 -/

section Lemma32Refutation

private def weightQ3 {k : Type*} [Field k] (pt : AffinePoint k 3) : k := by
  classical
  exact if pt.1.1 = 0 then -1 else 1

private lemma weightQ3_ne_zero {k : Type*} [Field k] (pt : AffinePoint k 3) : weightQ3 pt ≠ 0 := by
  classical
  dsimp only [weightQ3]; split_ifs <;> norm_num

private lemma exists_q3_sample_pts {k : Type*} [Field k] [Finite k]
    (hq : Nat.card k = 3 ^ 2) (hodd : Odd 3) :
    ∃ (c₀ b₁ : k) (p00 p0c p0nc p1b : AffinePoint k 3),
      c₀ ≠ 0 ∧ p00.1 = (0, 0) ∧ p0c.1 = (0, c₀) ∧ p0nc.1 = (0, -c₀) ∧ p1b.1 = (1, b₁) := by
  obtain ⟨c₀, hc₀⟩ := exists_nonzero_traceZero hq hodd
  obtain ⟨b₁, hb₁⟩ := (exists_affinePoint_snd_iff k 3 hq hodd).mpr (one_pow ((3 ^ 2 + 1) / 2))
  have hmem (c : k) (hc : c ^ 3 + c = 0) : c ^ 3 + c = (0 : k) ^ ((3 + 1) / 2) := by
    rw [show (3 + 1) / 2 = 2 by decide, zero_pow (by decide), hc]
  exact ⟨c₀.1, b₁, ⟨(0, 0), by simp⟩,
    ⟨(0, c₀.1), hmem _ ((mem_traceZeroSubgroup_iff hq).mp c₀.2)⟩,
    ⟨(0, -c₀.1), hmem _ ((mem_traceZeroSubgroup_iff hq).mp (neg_mem c₀.2))⟩,
    ⟨(1, b₁), hb₁⟩, hc₀, rfl, rfl, rfl, rfl⟩

private lemma sum_weighted_monomial_q3_eq_zero {k : Type*} [Field k] [Finite k]
    (hq : Nat.card k = 3 ^ 2) (hodd : Odd 3)
    (i j : ℕ) (hle : 3 * i + 2 * j ≤ 15) (hj : j ≤ 2) :
    ∑ pt : AffinePoint k 3, weightQ3 pt * pt.1.1 ^ i * pt.1.2 ^ j = 0 := by
  classical
  let _ := Fintype.ofFinite k; let _ : Fintype {a : k // a ^ 5 = a} := Fintype.ofFinite _
  have h3 : (3 : k) = 0 := by simpa using natCast_q_eq_zero hq
  let w : k → k := fun a ↦ if a = 0 then -1 else 1
  rw [← Fintype.sum_equiv (affinePointProdEquiv k 3 hq hodd)
    (fun ⟨a, c⟩ ↦ w a.1 * a.1 ^ i * (affineFiberBase k 3 hq hodd a + c.1) ^ j)
    (fun pt ↦ weightQ3 pt * pt.1.1 ^ i * pt.1.2 ^ j) fun _ ↦ rfl, Fintype.sum_prod_type]
  have hfib (a : {a : k // a ^ ((3 ^ 2 + 1) / 2) = a}) :
      ∑ c : traceZeroSubgroup k 3 hq, w a.1 * a.1 ^ i * (affineFiberBase k 3 hq hodd a + c.1) ^ j =
        if j = 2 then w a.1 * a.1 ^ i else 0 := by
    rw [← Finset.mul_sum]
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl
    · simp only [pow_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
        ← Nat.card_eq_fintype_card, natCard_traceZeroSubgroup k 3 hq hodd, Nat.cast_ofNat, h3,
        mul_zero, OfNat.zero_ne_ofNat, ↓reduceIte]
    · simp only [pow_one, sum_traceZero_add_q3_eq_zero hq hodd, mul_zero,
        OfNat.one_ne_ofNat, ↓reduceIte]
    · simp only [sum_traceZero_add_q3_sq_eq_one hq hodd, mul_one, ↓reduceIte]
  simp_rw [hfib]
  by_cases hj2 : j = 2
  · subst hj2; simp only [ite_true]; have hi_le : i ≤ 3 := by omega
    have hcardB : Fintype.card {a : k // a ^ ((3 ^ 2 + 1) / 2) = a} = 5 := by
      rw [← Nat.card_eq_fintype_card, natCard_affineBase_eq k 3 hq hodd]; decide
    rcases Nat.eq_zero_or_pos i with rfl | hi_pos
    · let zB : {a : k // a ^ ((3 ^ 2 + 1) / 2) = a} := ⟨0, zero_pow (by decide)⟩
      have hsplit (a : {a : k // a ^ ((3 ^ 2 + 1) / 2) = a}) :
          w a.1 * a.1 ^ 0 = 1 + if a = zB then (-2 : k) else 0 := by
        by_cases ha : a.1 = 0
        · have haz : a = zB := Subtype.ext ha; simp [w, haz, zB]; ring
        · simp [w, ha, show a ≠ zB from fun h ↦ ha (congrArg Subtype.val h)]
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        hcardB, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ite_true]; linear_combination h3
    · simp_rw [show ∀ a : {a : k // a ^ ((3 ^ 2 + 1) / 2) = a}, w a.1 * a.1 ^ i = a.1 ^ i from
        fun a ↦ by by_cases ha : a.1 = 0 <;> simp [w, ha, zero_pow hi_pos.ne']]
      obtain ⟨ζ, hζ0, hζ⟩ := exists_pow_succ_ne_of_card_gt (d := 2) (by decide)
        (by rw [hcardB]; decide : 3 < Fintype.card {a : k // a ^ ((3 ^ 2 + 1) / 2) = a})
      have hζ5 : ζ.1 ^ 5 = ζ.1 := by simpa only [show (3 ^ 2 + 1) / 2 = 5 by decide] using ζ.2
      have hζ4 : ζ.1 ^ 4 = 1 := mul_right_cancel₀ hζ0 (by rw [← pow_succ, hζ5, one_mul])
      have hζ2 : ζ.1 ^ 2 ≠ 1 := fun h2 ↦ hζ (by rw [pow_succ', h2, mul_one])
      have hζi : ζ.1 ^ i ≠ 1 := by
        rcases (by omega : i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl
        · exact fun h1 ↦ hζ2 (by rw [pow_one] at h1; rw [h1, one_pow])
        · exact hζ2
        · exact fun h3' ↦ hζ2 (by rw [pow_succ, h3', one_mul] at hζ4; rw [hζ4, one_pow])
      exact sum_subtype_pow_eq_zero ζ hζ0 (fun a ↦ by rw [mul_pow, ζ.2, a.2]) hζi
  · simp [hj2]

private lemma dotProduct_agCode13_weighted_eq_zero {k : Type*} [Field k] [Finite k]
    (hq : Nat.card k = 3 ^ 2) (hodd : Odd 3) [Fact (Irreducible (equationPolynomial k 3))] :
    ∀ v ∈ agCode k 3 hq hodd 13,
      v ⬝ᵥ (fun pt ↦ weightQ3 pt * ev1Q3 hq hodd pt) = 0 ∧
        v ⬝ᵥ (fun pt ↦ weightQ3 pt * evYQ3 hq hodd pt) = 0 := by
  intro v hv; obtain ⟨f, rfl⟩ := (mem_agCode_iff hq).mp hv
  let B := trueRiemannRochBasis k 3 hq hodd 13
  let eval13 := Divisor.goppaEvalLinearMap (degree_affinePlace k 3 hq hodd)
    (coeff_zsmul_inftyPlace_affinePlace k 3 hq hodd 13)
  have horth (p : trueMonomialIdx 3 13) :
      eval13 (B p) ⬝ᵥ (fun pt ↦ weightQ3 pt * ev1Q3 hq hodd pt) = 0 ∧
        eval13 (B p) ⬝ᵥ (fun pt ↦ weightQ3 pt * evYQ3 hq hodd pt) = 0 := by
    obtain ⟨hp3, hple⟩ := (mem_trueMonomialIdx_iff (by decide : 1 ≤ 3)).mp p.2
    have hple' : p.1.1 * 3 + p.1.2 * 2 ≤ 13 := by
      have : ((p.1.1 * 3 + p.1.2 * ((3 + 1) / 2) : ℕ) : ℤ) ≤ 13 := hple; omega
    have hevB (pt : AffinePoint k 3) : eval13 (B p) pt = pt.1.1 ^ p.1.1 * pt.1.2 ^ p.1.2 := by
      rw [show B p = ⟨monomialFn k 3 p.1, monomialFn_mem_riemannRochSpace k 3 hq hodd hple⟩ from
        Subtype.ext (trueRiemannRochBasis_apply k 3 hq hodd 13 p),
        goppaEvalLinearMap_monomialFn hq hodd p.1 hple pt]
    constructor
    · simp only [dotProduct, hevB, ev1Q3_apply, mul_one]
      rw [← sum_weighted_monomial_q3_eq_zero hq hodd p.1.1 p.1.2 (by omega) (by omega)]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · simp only [dotProduct, hevB, evYQ3_apply]
      rcases (by omega : p.1.2 ≤ 1 ∨ p.1.2 = 2) with hj1 | hj2
      · rw [← sum_weighted_monomial_q3_eq_zero hq hodd p.1.1 (p.1.2 + 1) (by omega) (by omega)]
        exact Finset.sum_congr rfl fun _ _ ↦ by rw [pow_succ]; ring
      · have hterm (pt : AffinePoint k 3) : pt.1.1 ^ p.1.1 * pt.1.2 ^ p.1.2 *
            (weightQ3 pt * pt.1.2) = weightQ3 pt * pt.1.1 ^ (p.1.1 + 2) * pt.1.2 ^ 0 -
              weightQ3 pt * pt.1.1 ^ p.1.1 * pt.1.2 ^ 1 := by
          rw [hj2, pow_add, pow_zero, pow_one]
          linear_combination weightQ3 pt * pt.1.1 ^ p.1.1 *
            (by simpa using pt.2 : pt.1.2 ^ 3 + pt.1.2 = pt.1.1 ^ 2)
        simp_rw [hterm, Finset.sum_sub_distrib]
        rw [sum_weighted_monomial_q3_eq_zero hq hodd (p.1.1 + 2) 0 (by omega) (by decide),
          sum_weighted_monomial_q3_eq_zero hq hodd p.1.1 1 (by omega) (by decide), sub_zero]
  rw [(B.sum_repr f).symm, map_sum, sum_dotProduct, sum_dotProduct]
  simp_rw [map_smul, smul_dotProduct, smul_eq_mul]
  exact ⟨Finset.sum_eq_zero fun p _ ↦ by rw [(horth p).1, mul_zero],
    Finset.sum_eq_zero fun p _ ↦ by rw [(horth p).2, mul_zero]⟩

private lemma agCode13_eq_euclideanDual_span {k : Type*} [Field k] [Finite k]
    (hq : Nat.card k = 3 ^ 2) (hodd : Odd 3) [Fact (Irreducible (equationPolynomial k 3))] :
    agCode k 3 hq hodd 13 = Submodule.euclideanDual
      (Submodule.span k {fun pt ↦ weightQ3 pt * ev1Q3 hq hodd pt,
        fun pt ↦ weightQ3 pt * evYQ3 hq hodd pt}) := by
  let u₁ : AffinePoint k 3 → k := fun pt ↦ weightQ3 pt * ev1Q3 hq hodd pt
  let u₂ : AffinePoint k 3 → k := fun pt ↦ weightQ3 pt * evYQ3 hq hodd pt
  let S : Submodule k (AffinePoint k 3 → k) := Submodule.span k {u₁, u₂}
  have hle : agCode k 3 hq hodd 13 ≤ Submodule.euclideanDual S := by
    intro v hv; rw [Submodule.mem_euclideanDual_span]; rintro x (rfl | rfl)
    · rw [dotProduct_comm]; exact (dotProduct_agCode13_weighted_eq_zero hq hodd v hv).1
    · rw [dotProduct_comm]; exact (dotProduct_agCode13_weighted_eq_zero hq hodd v hv).2
  have hcard : Fintype.card (AffinePoint k 3) = 15 := by
    rw [← Nat.card_eq_fintype_card, natCard_affinePoint_eq k 3 hq hodd]; decide
  have hg : genus k (FunctionField k 3) = 1 := by rw [genus_eq k 3 hq hodd]; decide
  have hdim13 : Module.finrank k (agCode k 3 hq hodd 13) = 13 := by
    rw [finrank_agCode_of_nonspecial k 3 hq hodd (m := 13) (by omega) (by omega), hg]; decide
  have hli : LinearIndependent k ![u₁, u₂] := by
    rw [Fintype.linearIndependent_iff]; intro c hc
    rcases exists_q3_sample_pts hq hodd with ⟨c₀, _, p00, p0c, _, _, hc₀, h00, h0c, _, _⟩
    have hc00 := congrFun hc p00; have hc0c := congrFun hc p0c
    simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, u₁, u₂, ev1Q3_apply, evYQ3_apply, weightQ3]
      at hc00 hc0c
    rw [h00] at hc00; rw [h0c] at hc0c; dsimp only at hc00 hc0c
    have hc0 : c 0 = 0 := by simpa using hc00
    have hc1 : c 1 = 0 := by
      rw [hc0] at hc0c; exact (mul_eq_zero.mp (by simpa using hc0c)).resolve_right hc₀
    intro i; fin_cases i <;> assumption
  have hdimS : Module.finrank k S = 2 := by
    rw [show S = Submodule.span k (Set.range ![u₁, u₂]) by
      simp [S, Matrix.range_cons, Matrix.range_empty, Set.pair_comm],
      finrank_span_eq_card hli, Fintype.card_fin]
  have hsum := Submodule.finrank_add_finrank_euclideanDual S; rw [hdimS, hcard] at hsum
  have hdim_dual : Module.finrank k (Submodule.euclideanDual S) = 13 := by omega
  exact Submodule.eq_of_le_of_finrank_eq hle (hdim13.trans hdim_dual.symm)

private lemma agCode2_eq_span_ev1_evY {k : Type*} [Field k] [Finite k]
    (hq : Nat.card k = 3 ^ 2) (hodd : Odd 3) [Fact (Irreducible (equationPolynomial k 3))] :
    agCode k 3 hq hodd 2 = Submodule.span k {ev1Q3 hq hodd, evYQ3 hq hodd} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro c hc; obtain ⟨f, rfl⟩ := (mem_agCode_iff hq).mp hc
    let B := trueRiemannRochBasis k 3 hq hodd 2
    let eval2 := Divisor.goppaEvalLinearMap (degree_affinePlace k 3 hq hodd)
      (coeff_zsmul_inftyPlace_affinePlace k 3 hq hodd 2)
    rw [(B.sum_repr f).symm, map_sum]
    refine Submodule.sum_mem _ fun p _ ↦ ?_; rw [map_smul]; refine Submodule.smul_mem _ _ ?_
    rcases p with ⟨⟨i, j⟩, hp⟩
    obtain ⟨_, hle⟩ := (mem_trueMonomialIdx_iff (by decide : 1 ≤ 3)).mp hp
    have hle' : i * 3 + j * 2 ≤ 2 := by
      have : ((i * 3 + j * ((3 + 1) / 2) : ℕ) : ℤ) ≤ 2 := hle; omega
    have hBp : B ⟨(i, j), hp⟩ = ⟨monomialFn k 3 (i, j),
        monomialFn_mem_riemannRochSpace k 3 hq hodd hle⟩ :=
      Subtype.ext (trueRiemannRochBasis_apply k 3 hq hodd 2 ⟨(i, j), hp⟩)
    have hi0 : i = 0 := by nlinarith
    subst hi0; rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · rw [show eval2 (B ⟨(0, 0), hp⟩) = ev1Q3 hq hodd from funext fun pt ↦ by
        simp [eval2, hBp, goppaEvalLinearMap_monomialFn hq hodd (0, 0) hle pt, ev1Q3_apply]]
      exact Submodule.subset_span (Set.mem_insert _ _)
    · rw [show eval2 (B ⟨(0, 1), hp⟩) = evYQ3 hq hodd from funext fun pt ↦ by
        simp [eval2, hBp, goppaEvalLinearMap_monomialFn hq hodd (0, 1) hle pt, evYQ3_apply]]
      exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  · rintro _ (rfl | rfl) <;> exact (mem_agCode_iff hq).mpr ⟨_, rfl⟩

private lemma hermitianDual_agCode2_eq_euclideanDual_cubes {k : Type*} [Field k] [Finite k]
    (hq : Nat.card k = 3 ^ 2) (hodd : Odd 3) [Fact (Irreducible (equationPolynomial k 3))] :
    Submodule.hermitianDual 3 hq (agCode k 3 hq hodd 2) = Submodule.euclideanDual
      (Submodule.span k {fun pt ↦ ev1Q3 hq hodd pt ^ 3, fun pt ↦ evYQ3 hq hodd pt ^ 3}) := by
  ext c; rw [Submodule.mem_hermitianDual', agCode2_eq_span_ev1_evY hq hodd,
    Submodule.mem_euclideanDual_span]
  constructor
  · rintro hc g (rfl | rfl) <;>
      simpa [dotProduct, CodingTheory.hermitianInner_def] using
        hc _ (Submodule.subset_span (by simp))
  · intro hc x hx
    refine Submodule.span_induction ?_ (by simp [CodingTheory.hermitianInner_zero_left hq])
      (fun a b _ _ ha hb ↦ by rw [CodingTheory.hermitianInner_add_left hq, ha, hb, add_zero])
      (fun r a _ ha ↦ by rw [CodingTheory.hermitianInner_smul_left, ha, mul_zero]) hx
    rintro g (rfl | rfl) <;> simpa [dotProduct, CodingTheory.hermitianInner_def] using hc (by simp)

/-- **Case-2 refutation of `Lemma 3.2` (`\label{lemma32}`, `access.tex:175-181`) for every
canonical divisor `W` linearly equivalent to `div(dx)`**: over any finite field `k` of cardinality
`3 ^ 2` (`q = 3`, `m = 2`), `agCode k 3 hq hodd 2`'s Hermitian dual is not equal to
`C_L(D, D - 2 P_∞ + W)`. -/
theorem not_lemma32_q3_m2 (k : Type*) [Field k] [Finite k]
    (hq : Nat.card k = 3 ^ 2) (hodd : Odd 3) [Fact (Irreducible (equationPolynomial k 3))]
    (W : Divisor k (FunctionField k 3))
    (hlin :
      let _ := isSeparable_adjoin_genX k 3 hq hodd
      (Place.orderSystem (isFunctionField k 3)).LinearlyEquivalent W
        (weilDifferentialDivisor (isFunctionField k 3) (isIntegrallyClosedIn k 3 hq hodd)
          (weilDifferentialOfSeparating (isFunctionField k 3) (transcendental_genX k 3)).2
          (coe_weilDifferentialOfSeparating_ne_zero (isFunctionField k 3)
            (transcendental_genX k 3))))
    (hW : ∀ pt : AffinePoint k 3,
      (affineEvalDivisor k 3 hq hodd -
        2 • WeilDivisor.ofPoint (inftyPlace k 3 hq hodd) + W).coeff
        (affinePlace k 3 hq hodd pt) = 0) :
    Submodule.hermitianDual 3 hq (agCode k 3 hq hodd 2) ≠
      Divisor.goppaEvalCode (degree_affinePlace k 3 hq hodd) hW := by
  intro heq; let _ := isSeparable_adjoin_genX k 3 hq hodd
  let F := FunctionField k 3; let hF := isFunctionField k 3; let Pinf := inftyPlace k 3 hq hodd
  have hg : genus k F = 1 := by rw [genus_eq k 3 hq hodd]; decide
  have hdx0 : weilDifferentialDivisor hF (isIntegrallyClosedIn k 3 hq hodd)
      (weilDifferentialOfSeparating hF (transcendental_genX k 3)).2
      (coe_weilDifferentialOfSeparating_ne_zero hF (transcendental_genX k 3)) = 0 := by
    have hdx := weilDifferentialDivisor_dx k 3 hq hodd; dsimp only at hdx; rw [hdx, hg]; simp
  dsimp only at hlin; rw [hdx0] at hlin
  obtain ⟨z₀, hz₀⟩ := (Divisor.linearlyEquivalent_iff hF).mp hlin; rw [sub_zero] at hz₀
  let uS : Fˣ := Units.mk0 (genX k 3 ^ ((3 ^ 2 + 1) / 2) - genX k 3)
    (genX_pow_sub_genX_ne_zero k 3 hq hodd)
  have huS : Divisor.principal hF uS = affineEvalDivisor k 3 hq hodd -
      (15 : ℤ) • WeilDivisor.ofPoint Pinf := by
    simpa only [show ((3 ^ 3 + 3) / 2 : ℕ) = 15 by decide, Nat.cast_ofNat] using
      principal_genX_pow_sub_genX k 3 hq hodd
  let z : Fˣ := z₀ * uS
  have hz_eq : (13 : ℤ) • WeilDivisor.ofPoint Pinf - Divisor.principal hF z⁻¹ =
      affineEvalDivisor k 3 hq hodd - 2 • WeilDivisor.ofPoint Pinf + W := by
    rw [Divisor.principal_inv, Divisor.principal_mul, hz₀, huS]; abel_nf
  have hz_ord (pt : AffinePoint k 3) : (affinePlace k 3 hq hodd pt).ord ((z⁻¹ : Fˣ) : F) = 0 := by
    have h1 := congrArg (·.coeff (affinePlace k 3 hq hodd pt)) hz_eq; dsimp only [Pinf] at h1
    rw [WeilDivisor.coeff_sub, coeff_zsmul_inftyPlace_affinePlace, Divisor.coeff_principal,
      zero_sub, hW pt] at h1; omega
  have hcode_map := goppaEvalCode_map_monomialEquiv_sub_principal hF
    (degree_affinePlace k 3 hq hodd) (coeff_zsmul_inftyPlace_affinePlace k 3 hq hodd 13) hz_ord
  have hcode_congr : ∀ {G' : Divisor k F}
      (hG' : (13 : ℤ) • WeilDivisor.ofPoint Pinf - Divisor.principal hF z⁻¹ = G')
      (hW' : ∀ pt : AffinePoint k 3, G'.coeff (affinePlace k 3 hq hodd pt) = 0),
      Divisor.goppaEvalCode (degree_affinePlace k 3 hq hodd) (coeff_sub_principal_eq_zero hF
        (coeff_zsmul_inftyPlace_affinePlace k 3 hq hodd 13) hz_ord) =
        Divisor.goppaEvalCode (degree_affinePlace k 3 hq hodd) hW' := by rintro _ rfl _; rfl
  rw [hcode_congr hz_eq hW, ← agCode_def] at hcode_map
  let u := evalUnitsOfOrdZero (degree_affinePlace k 3 hq hodd) hz_ord
  let z' : AffinePoint k 3 → k := fun pt ↦ ((u pt)⁻¹ : kˣ) * weightQ3 pt
  have hdual_le : Submodule.euclideanDual (Submodule.span k
        {fun pt ↦ z' pt * ev1Q3 hq hodd pt, fun pt ↦ z' pt * evYQ3 hq hodd pt}) ≤
      Submodule.euclideanDual (Submodule.span k
        {fun pt ↦ ev1Q3 hq hodd pt ^ 3, fun pt ↦ evYQ3 hq hodd pt ^ 3}) := by
    intro c hc; rw [Submodule.mem_euclideanDual_span] at hc
    rw [← hermitianDual_agCode2_eq_euclideanDual_cubes hq hodd, heq, ← hcode_map, Submodule.mem_map]
    refine ⟨fun pt ↦ ((u pt)⁻¹ : kˣ) * c pt, ?_, funext fun pt ↦ ?_⟩
    · rw [agCode13_eq_euclideanDual_span hq hodd, Submodule.mem_euclideanDual_span]
      rintro g (rfl | rfl)
      · convert hc (Set.mem_insert _ _) using 1
        exact Finset.sum_congr rfl fun pt _ ↦ by simp only [z']; ring
      · convert hc (Set.mem_insert_of_mem _ (Set.mem_singleton _)) using 1
        exact Finset.sum_congr rfl fun pt _ ↦ by simp only [z']; ring
    · simp only [LinearEquiv.coe_coe, monomialEquiv_apply, Equiv.refl_symm, Equiv.refl_apply]
      dsimp only [u]; rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
  have hspan_le := Submodule.euclideanDual_le_euclideanDual_iff.mp hdual_le
  obtain ⟨α, β, hαβ⟩ :=
    Submodule.mem_span_pair.mp (hspan_le (Submodule.subset_span (Set.mem_insert _ _)))
  obtain ⟨γ, δ, hγδ⟩ := Submodule.mem_span_pair.mp
    (hspan_le (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hpt1 (pt : AffinePoint k 3) : 1 = z' pt * (α + β * pt.1.2) := by
    have h := congrFun hαβ pt; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev1Q3_apply,
      evYQ3_apply, one_pow, mul_one] at h; linear_combination -h
  have hptY (pt : AffinePoint k 3) : pt.1.1 ^ 2 - pt.1.2 = z' pt * (γ + δ * pt.1.2) := by
    have h := congrFun hγδ pt; have hpt : pt.1.2 ^ 3 + pt.1.2 = pt.1.1 ^ 2 := by simpa using pt.2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev1Q3_apply, evYQ3_apply, mul_one] at h
    linear_combination -h - hpt
  have hrel (pt : AffinePoint k 3) : γ + δ * pt.1.2 = (α + β * pt.1.2) * (pt.1.1 ^ 2 - pt.1.2) :=
    mul_left_cancel₀ (mul_ne_zero (Units.ne_zero _) (weightQ3_ne_zero pt)) <| by
      rw [← hptY pt, ← mul_assoc, ← hpt1 pt, one_mul]
  rcases exists_q3_sample_pts hq hodd with ⟨c₀, _, p00, p0c, p0nc, p1b, hc₀, h00, h0c, h0nc, h1b⟩
  have hr00 := hrel p00; have hr0c := hrel p0c; have hr0nc := hrel p0nc; have hr1 := hrel p1b
  rw [h00] at hr00; rw [h0c] at hr0c; rw [h0nc] at hr0nc; rw [h1b] at hr1
  dsimp only at hr00 hr0c hr0nc hr1
  simp only [zero_pow (by decide : 2 ≠ 0), one_pow, neg_zero, zero_sub, mul_zero, add_zero]
    at hr00 hr0c hr0nc hr1
  have h2ne : (2 : k) ≠ 0 :=
    fun h20 ↦ one_ne_zero (by linear_combination natCast_q_eq_zero hq - h20)
  have hβ0 : β = 0 := (mul_eq_zero.mp (by linear_combination hr0c + hr0nc - 2 * hr00 :
    (2 : k) * c₀ ^ 2 * β = 0)).resolve_left (mul_ne_zero h2ne (pow_ne_zero 2 hc₀))
  have hδα : δ = -α := by
    have hdif : c₀ * (δ + α) = 0 := by linear_combination hr0c - hr00 - c₀ ^ 2 * hβ0
    linear_combination (mul_eq_zero.mp hdif).resolve_left hc₀
  simp only [hβ0, zero_mul, add_zero, hδα] at hr1
  have hα0 : α = 0 := by linear_combination hr00 - hr1
  have h10 := hpt1 p00; rw [h00] at h10; dsimp only at h10
  simp only [hα0, hβ0, mul_zero, add_zero] at h10; exact one_ne_zero h10

/-- **Corollary of `not_lemma32_q3_m2` for every Riemann–Roch canonical divisor `W`**:
since in genus `1`, any `W` with `W.IsRiemannRochDivisor (genus k (FunctionField k 3))` is
linearly equivalent to `div(dx) = 0`, `C_2^{⊥_H} ≠ C_L(D, D - 2 P_∞ + W)`. -/
theorem not_lemma32_q3_m2_of_isRiemannRochDivisor (k : Type*) [Field k] [Finite k]
    (hq : Nat.card k = 3 ^ 2) (hodd : Odd 3) [Fact (Irreducible (equationPolynomial k 3))]
    (W : Divisor k (FunctionField k 3))
    (hRR : W.IsRiemannRochDivisor (genus k (FunctionField k 3)))
    (hW : ∀ pt : AffinePoint k 3,
      (affineEvalDivisor k 3 hq hodd -
        2 • WeilDivisor.ofPoint (inftyPlace k 3 hq hodd) + W).coeff
        (affinePlace k 3 hq hodd pt) = 0) :
    Submodule.hermitianDual 3 hq (agCode k 3 hq hodd 2) ≠
      Divisor.goppaEvalCode (degree_affinePlace k 3 hq hodd) hW := by
  let _ := isSeparable_adjoin_genX k 3 hq hodd
  let hF := isFunctionField k 3; let hex := isIntegrallyClosedIn k 3 hq hodd
  exact not_lemma32_q3_m2 k hq hodd W
    (hRR.linearlyEquivalent hF hex (isRiemannRochDivisor_weilDifferentialDivisor hF hex _ _)) hW

/-- At `q = 3, m = 2`, the Hermitian dual of `agCode k 3 hq hodd 2` differs from its Euclidean
dual `Submodule.euclideanDual (agCode k 3 hq hodd 2)`. -/
theorem hermitianDual_agCode_q3_m2_ne_euclideanDual (k : Type*) [Field k] [Finite k]
    (hq : Nat.card k = 3 ^ 2) (hodd : Odd 3) [Fact (Irreducible (equationPolynomial k 3))] :
    Submodule.hermitianDual 3 hq (agCode k 3 hq hodd 2) ≠
      Submodule.euclideanDual (agCode k 3 hq hodd 2) := by
  intro heq
  have hY_mem : (fun pt ↦ evYQ3 hq hodd pt ^ 3) ∈ agCode k 3 hq hodd 2 :=
    Submodule.euclideanDual_injective
      ((hermitianDual_agCode2_eq_euclideanDual_cubes hq hodd).symm.trans heq) ▸
      Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  obtain ⟨α, β, hαβ⟩ := Submodule.mem_span_pair.mp (agCode2_eq_span_ev1_evY hq hodd ▸ hY_mem)
  have hpt (pt : AffinePoint k 3) : pt.1.1 ^ 2 - pt.1.2 = α + β * pt.1.2 := by
    have h := congrFun hαβ pt; have hpt : pt.1.2 ^ 3 + pt.1.2 = pt.1.1 ^ 2 := by simpa using pt.2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ev1Q3_apply, evYQ3_apply, mul_one] at h
    linear_combination -h - hpt
  rcases exists_q3_sample_pts hq hodd with ⟨c₀, _, p00, p0c, _, p1b, hc₀, h00, h0c, _, h1b⟩
  have hp0 := hpt p00; have hp0c := hpt p0c; have hp1 := hpt p1b
  rw [h00] at hp0; rw [h0c] at hp0c; rw [h1b] at hp1; dsimp only at hp0 hp0c hp1
  simp only [zero_pow (by decide : 2 ≠ 0), zero_sub, mul_zero, add_zero, one_pow] at hp0 hp0c hp1
  have hα0 : α = 0 := by linear_combination -hp0
  have hβ1 : β = -1 := by
    have hdif : c₀ * (β + 1) = 0 := by linear_combination hp0 - hp0c
    linear_combination (mul_eq_zero.mp hdif).resolve_left hc₀
  rw [hα0, hβ1, zero_add] at hp1; exact one_ne_zero (by linear_combination hp1)

/-- At `q = 3, m = 2`, the Hermitian dual of `agCode k 3 hq hodd 2` differs from the
differential Goppa code `Divisor.goppaDiffCode (affinePlace k 3 hq hodd) (2 • P_∞)`. -/
theorem hermitianDual_agCode_q3_m2_ne_goppaDiffCode (k : Type*) [Field k] [Finite k]
    (hq : Nat.card k = 3 ^ 2) (hodd : Odd 3) [Fact (Irreducible (equationPolynomial k 3))] :
    Submodule.hermitianDual 3 hq (agCode k 3 hq hodd 2) ≠
      Divisor.goppaDiffCode (affinePlace k 3 hq hodd)
        ((2 : ℤ) • WeilDivisor.ofPoint (inftyPlace k 3 hq hodd)) := by
  rw [← euclideanDual_goppaEvalCode_curve k 3 hq hodd
    (coeff_zsmul_inftyPlace_affinePlace k 3 hq hodd 2), ← agCode_def]
  exact hermitianDual_agCode_q3_m2_ne_euclideanDual k hq hodd

end Lemma32Refutation

/-! ### 3. Joint standing-hypothesis non-vacuity witness -/

section NonVacuity

/-- **Joint standing-hypothesis non-vacuity witness**: over `k = GaloisField 3 2` (`q = 3`),
all standing curve assumptions hold (`Nat.card k = 3 ^ 2`, `Odd 3`, irreducible curve polynomial,
`genus = 1`, `15` affine rational points, Hasse–Weil maximality), together with both Case-2
refutations (`¬ IsHermitianSelfOrthogonal` at `m = 2` and failure of `Lemma 3.2` for every
canonical divisor `W`). -/
theorem nonvacuity_joint_refutation :
    let k := GaloisField 3 2
    have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    have hq : Nat.card k = 3 ^ 2 := GaloisField.card 3 2 (by decide)
    have hodd : Odd 3 := by decide
    let _ : Fact (Irreducible (equationPolynomial k 3)) := factIrreducible hq hodd
    Nat.card k = 3 ^ 2 ∧ Odd 3 ∧ Fact (Irreducible (equationPolynomial k 3)) ∧
      genus k (FunctionField k 3) = 1 ∧ Nat.card (AffinePoint k 3) = 15 ∧
      PaperLib.FunctionField.IsHasseWeilMaximal k (FunctionField k 3) ∧
      ¬ Submodule.IsHermitianSelfOrthogonal 3 hq (agCode k 3 hq hodd 2) ∧
      (∀ (W : Divisor k (FunctionField k 3))
        (hW : ∀ pt : AffinePoint k 3,
          (affineEvalDivisor k 3 hq hodd -
            2 • WeilDivisor.ofPoint (inftyPlace k 3 hq hodd) + W).coeff
            (affinePlace k 3 hq hodd pt) = 0),
        W.IsRiemannRochDivisor (genus k (FunctionField k 3)) →
        Submodule.hermitianDual 3 hq (agCode k 3 hq hodd 2) ≠
          Divisor.goppaEvalCode (degree_affinePlace k 3 hq hodd) hW) := by
  have _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let hq : Nat.card (GaloisField 3 2) = 3 ^ 2 := GaloisField.card 3 2 (by decide)
  let hfact : Fact (Irreducible (equationPolynomial (GaloisField 3 2) 3)) :=
    factIrreducible hq ⟨1, rfl⟩
  have hwit := witness_q3_points_and_genus; have h33 := not_theo33_q3_m2
  refine ⟨hq, ⟨1, rfl⟩, hfact, hwit.1, hwit.2.1, hwit.2.2.2, h33.2.2.2.2, fun W hW hRR ↦
    not_lemma32_q3_m2_of_isRiemannRochDivisor (GaloisField 3 2) hq ⟨1, rfl⟩ W hRR hW⟩

end NonVacuity

end

end Papers.arxiv_2404_08132
