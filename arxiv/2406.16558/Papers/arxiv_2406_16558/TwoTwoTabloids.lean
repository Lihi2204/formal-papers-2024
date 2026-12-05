module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Cullinan, "Unisingular Specht
   Modules", arXiv:2406.16558, https://arxiv.org/abs/2406.16558. Original paper copyright (c)
   2024 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Papers.arxiv_2406_16558.Defs
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic
public import TauCeti.GroupTheory.Perm.Partition

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.ZMod.Defs
import Mathlib.Dynamics.PeriodicPts.Defs
import Mathlib.GroupTheory.Perm.Fin
import Papers.arxiv_2406_16558.LinearAlgebra
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.Perm.OrbitCount.FinRotate
import TauCeti.LinearAlgebra.Charpoly.Permutation

/-!
# Section 4.1–4.2: Unisingularity of `S^{(n-2,2)}`, Reduction to `M^{(n-2,2)}`, and Tabloid Orbits

This module formalizes Section 4.1 and Section 4.2 of `arXiv:2406.16558` under standard Lean
axioms (Section 4.3 is completed in `Papers.arxiv_2406_16558.TwoTwoUnisingular`):

1. **Root multiplicities at `1` and `-1` and unisingularity of `S^{(n-2,2)}` (`n ≥ 5`)**:
   explicit formulas `rootMultiplicity_one_prod_X_pow_sub_one` and
   `rootMultiplicity_neg_one_prod_X_pow_sub_one` for products `∏ (X ^ d - 1)`, the orbit-count
   inequality `orbitCount π < orbitCount (MulAction.toPerm π)` on `2`-subsets for `n ≥ 5`,
   unisingularity of `S^{(n-2,2)}` (`isUnisingular_spechtModuleℂ_twoRow_two`), and Lemma
   `basic_lem` (`hasEigenvalue_one_twoTwoOnes_of_even`, together with `A_n` restriction and the
   `n = 4` counterexample `not_isUnisingular_spechtModuleℂ_twoRow_two_four` showing sharpness of
   `5 ≤ n`).
2. **Reduction to `M^{(n-2,2)}` at `-1` (Section 4.1)**: Lemma `std_mult`
   (`rootMultiplicity_neg_one_permutationModule_twoRow_one`) and Proposition `reduction`
   (`isRoot_neg_one_specht_twoRow_two_iff` and `hasEigenvalue_neg_one_specht_twoRow_two_iff`).
3. **Tabloid action and the `n = 7` example (Section 4.2)**: tabloid cardinality and dimension
   (`card_twoRowTabloid`, `finrank_permutationModuleFDRep_twoRow_two`), the general subset-action
   characteristic polynomial formula (`charpoly_permutationModuleFDRep_twoRow_two_eq_ofMulAction`),
   the odd-cycle orbit structure (`fullCycleType_powersetCard_two_finRotate_of_odd`), and the
   explicit `n = 7`, `λ = (5, 2)` example (`orbits_finRotate_seven_powersetCard_two`,
   `charpoly_permutationModule_five_two_finRotate_seven`).
## Source correspondence

Formalizes `main.tex` (`arXiv:2406.16558`, Section 4.1–4.2,
lines 453–586):
* `basic_lem` (line 459): `hasEigenvalue_one_twoTwoOnes_of_even` (`n ≥ 5`; the `n = 4`
  counterexamples are proved in `Papers.arxiv_2406_16558.SmallClassifications`).
* `std_mult` (line 483): `rootMultiplicity_neg_one_permutationModule_twoRow_one`.
* `reduction` (line 495): `isRoot_neg_one_specht_twoRow_two_iff`,
  `hasEigenvalue_neg_one_specht_twoRow_two_iff`.
* Equation `(dim)` (line 513): `card_twoRowTabloid`, `finrank_permutationModuleFDRep_twoRow_two`.
* Example `n = 7, λ = (5, 2)` (lines 534–586): `finrank_permutationModule_five_two`,
  `orbits_finRotate_seven_powersetCard_two`,
  `charpoly_permutationModule_five_two_finRotate_seven`.

## Formalization Notes

At `n = 4`, `(2^2, 1^{4-4}) = (2, 2) = (4 - 2, 2)` fails to have eigenvalue `1` on `3`-cycles in
`A_4` (proved in `Papers.arxiv_2406_16558.SmallClassifications`), whereas all Section 4 claims
hold for every `n ≥ 5`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2406_16558

open Polynomial
open scoped Pointwise

/-! ### 1. Root Multiplicities and Unisingularity of `S^{(n-2,2)}` (`n ≥ 5`) -/

section UnisingularTwoRowTwo

private theorem X_pow_sub_one_ne_zero {d : ℕ} (hd : 0 < d) :
    (X ^ d - (1 : ℂ[X])) ≠ 0 :=
  (monic_X_pow_sub_C (1 : ℂ) hd.ne').ne_zero

private theorem rootMultiplicity_one_X_pow_sub_one {d : ℕ} (hd : 0 < d) :
    (X ^ d - (1 : ℂ[X])).rootMultiplicity 1 = 1 := by
  let q : ℂ[X] := ∑ i ∈ Finset.range d, X ^ i
  have hfac : q * (X - C (1 : ℂ)) = X ^ d - (1 : ℂ[X]) := by
    rw [C_1]
    exact geom_sum_mul X d
  have hq_eval : q.eval 1 ≠ 0 := by
    simp [q, hd.ne']
  have hq_ne : q ≠ 0 := fun h ↦ hq_eval (by simp [h])
  have hq_mult : q.rootMultiplicity 1 = 0 :=
    Polynomial.rootMultiplicity_eq_zero hq_eval
  have hx_ne : (X - C (1 : ℂ)) ≠ 0 := Polynomial.X_sub_C_ne_zero 1
  rw [← hfac, Polynomial.rootMultiplicity_mul (mul_ne_zero hq_ne hx_ne),
    hq_mult, Polynomial.rootMultiplicity_X_sub_C_self]

/-- For any multiset `M` of positive natural numbers, the multiplicity of `1` as a root of
`∏ d ∈ M, (X ^ d - 1)` over `ℂ` equals `M.card`. -/
theorem rootMultiplicity_one_prod_X_pow_sub_one (M : Multiset ℕ) (hM : ∀ d ∈ M, 0 < d) :
    (M.map fun d ↦ X ^ d - (1 : ℂ[X])).prod.rootMultiplicity 1 = M.card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons d t ih =>
    have hd : 0 < d := hM d (Multiset.mem_cons_self _ _)
    have ht : ∀ k ∈ t, 0 < k := fun k hk ↦ hM k (Multiset.mem_cons_of_mem hk)
    have hprod_ne : (t.map fun k ↦ X ^ k - (1 : ℂ[X])).prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 ↦ ?_
      obtain ⟨k, hk, hkeq⟩ := Multiset.mem_map.mp h0
      exact X_pow_sub_one_ne_zero (ht k hk) hkeq
    rw [Multiset.map_cons, Multiset.prod_cons,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (X_pow_sub_one_ne_zero hd) hprod_ne),
      rootMultiplicity_one_X_pow_sub_one hd, ih ht, Multiset.card_cons]
    omega

private theorem rootMultiplicity_neg_one_X_pow_sub_one {d : ℕ} (hd : 0 < d) :
    (X ^ d - (1 : ℂ[X])).rootMultiplicity (-1) = if Even d then 1 else 0 := by
  by_cases hev : Even d
  · rw [ite_eq_left hev]
    let q : ℂ[X] := ∑ i ∈ Finset.range d, X ^ i * C (-1 : ℂ) ^ (d - 1 - i)
    have hpow : C (-1 : ℂ) ^ d = 1 := by
      rw [← C.map_pow, hev.neg_one_pow, C_1]
    have hfac : q * (X - C (-1 : ℂ)) = X ^ d - (1 : ℂ[X]) := by
      calc
        q * (X - C (-1 : ℂ)) = X ^ d - C (-1 : ℂ) ^ d := geom_sum₂_mul X (C (-1 : ℂ)) d
        _ = X ^ d - 1 := by rw [hpow]
    have hq_eval : q.eval (-1) ≠ 0 := by
      have heval : q.eval (-1) = (d : ℂ) * (-1 : ℂ) ^ (d - 1) := by
        rw [← Polynomial.coe_evalRingHom, map_sum]
        have hterm : ∀ i ∈ Finset.range d,
            (Polynomial.evalRingHom (-1)) (X ^ i * C (-1 : ℂ) ^ (d - 1 - i)) =
              (-1 : ℂ) ^ (d - 1) := by
          intro i hi
          rw [Finset.mem_range] at hi
          simp only [Polynomial.coe_evalRingHom, eval_mul, eval_pow, eval_X, eval_C, ← pow_add]
          rw [show i + (d - 1 - i) = d - 1 by omega]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      rw [heval]
      exact mul_ne_zero (Nat.cast_ne_zero.mpr hd.ne') (pow_ne_zero _ (by norm_num))
    have hq_ne : q ≠ 0 := fun h ↦ hq_eval (by simp [h])
    have hx_ne : (X - C (-1 : ℂ)) ≠ 0 := Polynomial.X_sub_C_ne_zero (-1)
    rw [← hfac, Polynomial.rootMultiplicity_mul (mul_ne_zero hq_ne hx_ne),
      Polynomial.rootMultiplicity_eq_zero hq_eval, Polynomial.rootMultiplicity_X_sub_C_self,
      zero_add]
  · rw [ite_eq_right hev]
    refine Polynomial.rootMultiplicity_eq_zero ?_
    have hodd : Odd d := Nat.not_even_iff_odd.mp hev
    simp [Polynomial.IsRoot.def, hodd.neg_one_pow]
    norm_num

/-- For any multiset `M` of positive natural numbers, the multiplicity of `-1` as a root of
`∏ d ∈ M, (X ^ d - 1)` over `ℂ` equals `(M.filter Even).card`. -/
theorem rootMultiplicity_neg_one_prod_X_pow_sub_one (M : Multiset ℕ) (hM : ∀ d ∈ M, 0 < d) :
    (M.map fun d ↦ X ^ d - (1 : ℂ[X])).prod.rootMultiplicity (-1) = (M.filter Even).card := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons d t ih =>
    have hd : 0 < d := hM d (Multiset.mem_cons_self _ _)
    have ht : ∀ k ∈ t, 0 < k := fun k hk ↦ hM k (Multiset.mem_cons_of_mem hk)
    have hprod_ne : (t.map fun k ↦ X ^ k - (1 : ℂ[X])).prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 ↦ ?_
      obtain ⟨k, hk, hkeq⟩ := Multiset.mem_map.mp h0
      exact X_pow_sub_one_ne_zero (ht k hk) hkeq
    rw [Multiset.map_cons, Multiset.prod_cons,
      Polynomial.rootMultiplicity_mul (mul_ne_zero (X_pow_sub_one_ne_zero hd) hprod_ne),
      rootMultiplicity_neg_one_X_pow_sub_one hd, ih ht, Multiset.filter_cons]
    by_cases hev : Even d
    · rw [ite_eq_left hev, ite_eq_left hev, Multiset.singleton_add, Multiset.card_cons]
      omega
    · rw [ite_eq_right hev, ite_eq_right hev, zero_add, zero_add]

private theorem zpow_toPerm_powersetCard {α : Type*} [DecidableEq α] {r : ℕ}
    (π : Equiv.Perm α) (k : ℤ) (s : Set.powersetCard α r) :
    ((MulAction.toPerm π : Equiv.Perm (Set.powersetCard α r)) ^ k) s = (π ^ k) • s := by
  change ((MulAction.toPermHom (Equiv.Perm α) (Set.powersetCard α r) π) ^ k) s =
    (MulAction.toPermHom (Equiv.Perm α) (Set.powersetCard α r) (π ^ k)) s
  rw [← map_zpow (MulAction.toPermHom (Equiv.Perm α) (Set.powersetCard α r)) π k]

private theorem mem_smul_powersetCard_iff {α : Type*} [DecidableEq α] {r : ℕ}
    (g : Equiv.Perm α) (s : Set.powersetCard α r) (x : α) :
    x ∈ ((g • s : Set.powersetCard α r) : Finset α) ↔ g⁻¹ x ∈ (s : Finset α) := by
  rw [Set.powersetCard.coe_smul, Finset.mem_smul_finset]
  constructor
  · rintro ⟨y, hy, hyx⟩
    have hy' : y = g⁻¹ x := by
      rw [Equiv.Perm.smul_def] at hyx
      rw [← hyx, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    rwa [hy'] at hy
  · intro hx
    refine ⟨g⁻¹ x, hx, ?_⟩
    rw [Equiv.Perm.smul_def, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]

private theorem mk_zpow_apply_eq {α : Type*} (π : Equiv.Perm α) (k : ℤ) (x : α) :
    (Quotient.mk (Equiv.Perm.SameCycle.setoid π) ((π ^ k) x) :
      Quotient (Equiv.Perm.SameCycle.setoid π)) =
      Quotient.mk (Equiv.Perm.SameCycle.setoid π) x :=
  Quotient.sound ⟨-k, by
    rw [← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]⟩

private def orbitProj {n : ℕ} (π : Equiv.Perm (Fin n))
    [DecidableEq (Quotient (Equiv.Perm.SameCycle.setoid π))]
    (s : Set.powersetCard (Fin n) 2) :
    Finset (Quotient (Equiv.Perm.SameCycle.setoid π)) :=
  (s : Finset (Fin n)).image (Quotient.mk (Equiv.Perm.SameCycle.setoid π))

private theorem orbitProj_zpow {n : ℕ} (π : Equiv.Perm (Fin n))
    [DecidableEq (Quotient (Equiv.Perm.SameCycle.setoid π))] (k : ℤ)
    (s : Set.powersetCard (Fin n) 2) :
    orbitProj π ((π ^ k) • s) = orbitProj π s := by
  ext o
  rw [orbitProj, orbitProj, Finset.mem_image, Finset.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mem_smul_powersetCard_iff] at hx
    refine ⟨(π ^ k)⁻¹ x, hx, ?_⟩
    rw [← zpow_neg]
    exact mk_zpow_apply_eq π (-k) x
  · rintro ⟨y, hy, rfl⟩
    refine ⟨(π ^ k) y, ?_, mk_zpow_apply_eq π k y⟩
    rw [mem_smul_powersetCard_iff, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    exact hy

private theorem orbitProj_eq_of_sameCycle {n : ℕ} (π : Equiv.Perm (Fin n))
    [DecidableEq (Quotient (Equiv.Perm.SameCycle.setoid π))]
    {s t : Set.powersetCard (Fin n) 2}
    (hst : (MulAction.toPerm π : Equiv.Perm (Set.powersetCard (Fin n) 2)).SameCycle s t) :
    orbitProj π s = orbitProj π t := by
  obtain ⟨k, rfl⟩ := hst
  rw [zpow_toPerm_powersetCard, orbitProj_zpow]

private def AdjPair {n : ℕ} (π : Equiv.Perm (Fin n)) (s : Set.powersetCard (Fin n) 2) : Prop :=
  ∃ u ∈ (s : Finset (Fin n)), ∃ v ∈ (s : Finset (Fin n)), π u = v

private theorem adjPair_zpow {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℤ)
    (s : Set.powersetCard (Fin n) 2) :
    AdjPair π ((π ^ k) • s) ↔ AdjPair π s := by
  have hfwd : ∀ (m : ℤ) (t : Set.powersetCard (Fin n) 2),
      AdjPair π t → AdjPair π ((π ^ m) • t) := by
    rintro m t ⟨u, hu, v, hv, huv⟩
    refine ⟨(π ^ m) u, ?_, (π ^ m) v, ?_, ?_⟩
    · rw [mem_smul_powersetCard_iff, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
      exact hu
    · rw [mem_smul_powersetCard_iff, ← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
      exact hv
    · have hcomm : Commute π (π ^ m) := (Commute.refl π).zpow_right m
      rw [← Equiv.Perm.mul_apply, hcomm.eq, Equiv.Perm.mul_apply, huv]
  refine ⟨fun h ↦ ?_, hfwd k s⟩
  have h' := hfwd (-k) ((π ^ k) • s) h
  rwa [← mul_smul, ← zpow_add, neg_add_cancel, zpow_zero, one_smul] at h'

private theorem adjPair_eq_of_sameCycle {n : ℕ} (π : Equiv.Perm (Fin n))
    {s t : Set.powersetCard (Fin n) 2}
    (hst : (MulAction.toPerm π : Equiv.Perm (Set.powersetCard (Fin n) 2)).SameCycle s t) :
    AdjPair π s ↔ AdjPair π t := by
  obtain ⟨k, rfl⟩ := hst
  rw [zpow_toPerm_powersetCard, adjPair_zpow]

private theorem iter_ne_of_lt_minimalPeriod {n : ℕ} (π : Equiv.Perm (Fin n)) {x : Fin n}
    {a b : ℕ} (ha : a < Function.minimalPeriod π x) (hb : b < Function.minimalPeriod π x)
    (hab : a ≠ b) : (π^[a]) x ≠ (π^[b]) x := by
  have hinj := Function.iterate_injOn_Iio_minimalPeriod (f := ⇑π) (x := x)
  intro h
  exact hab ((hinj.eq_iff (Set.mem_Iio.mpr ha) (Set.mem_Iio.mpr hb)).mp h)

private theorem adjPair_succ_pair {n : ℕ} (π : Equiv.Perm (Fin n)) {x : Fin n}
    (hx : 4 ≤ Function.minimalPeriod π x) :
    AdjPair π ⟨{x, π x}, Finset.card_pair
      (iter_ne_of_lt_minimalPeriod π (a := 0) (b := 1) (by omega) (by omega) (by omega))⟩ := by
  refine ⟨x, by simp, π x, by simp, rfl⟩

private theorem not_adjPair_sq_pair {n : ℕ} (π : Equiv.Perm (Fin n)) {x : Fin n}
    (hx : 4 ≤ Function.minimalPeriod π x) :
    ¬ AdjPair π ⟨{x, π (π x)}, Finset.card_pair
      (iter_ne_of_lt_minimalPeriod π (a := 0) (b := 2) (by omega) (by omega) (by omega))⟩ := by
  rintro ⟨u, hu, v, hv, huv⟩
  change u ∈ ({x, π (π x)} : Finset (Fin n)) at hu
  change v ∈ ({x, π (π x)} : Finset (Fin n)) at hv
  simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with hu | hu <;> rcases hv with hv | hv
  · rw [hu, hv] at huv
    exact iter_ne_of_lt_minimalPeriod π (a := 1) (b := 0) (by omega) (by omega) (by omega) huv
  · rw [hu, hv] at huv
    exact iter_ne_of_lt_minimalPeriod π (a := 1) (b := 2) (by omega) (by omega) (by omega) huv
  · rw [hu, hv] at huv
    exact iter_ne_of_lt_minimalPeriod π (a := 3) (b := 0) (by omega) (by omega) (by omega) huv
  · rw [hu, hv] at huv
    exact iter_ne_of_lt_minimalPeriod π (a := 3) (b := 2) (by omega) (by omega) (by omega) huv

private theorem minimalPeriod_ge_of_orbitCard {n : ℕ} (π : Equiv.Perm (Fin n))
    [DecidableEq (Quotient (Equiv.Perm.SameCycle.setoid π))]
    (o : Quotient (Equiv.Perm.SameCycle.setoid π))
    {k : ℕ} (hk : k ≤ (Finset.univ.filter fun y : Fin n ↦
      Quotient.mk (Equiv.Perm.SameCycle.setoid π) y = o).card) :
    ∀ x : Fin n, Quotient.mk (Equiv.Perm.SameCycle.setoid π) x = o →
      k ≤ Function.minimalPeriod π x := by
  intro x hx
  rw [← Equiv.Perm.ncard_setOf_sameCycle π x]
  have hset : {y : Fin n | π.SameCycle x y} =
      ((Finset.univ.filter fun y : Fin n ↦
        Quotient.mk (Equiv.Perm.SameCycle.setoid π) y = o) : Set (Fin n)) := by
    ext y
    rw [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter]
    simp only [Finset.mem_univ, true_and, ← hx]
    exact ⟨fun h ↦ (Quotient.sound h).symm, fun h ↦ (Quotient.exact h).symm⟩
  rw [hset, Set.ncard_coe_finset]
  exact hk

/-- For `n ≥ 5`, every permutation `π : Equiv.Perm (Fin n)` has strictly more orbits on
`Set.powersetCard (Fin n) 2` than on `Fin n`. -/
theorem orbitCount_lt_orbitCount_powersetCard_two {n : ℕ} (hn : 5 ≤ n)
    (π : Equiv.Perm (Fin n)) :
    TauCeti.orbitCount π <
      TauCeti.orbitCount
        (MulAction.toPerm π : Equiv.Perm (Set.powersetCard (Fin n) 2)) := by
  classical
  let τ : Equiv.Perm (Set.powersetCard (Fin n) 2) := MulAction.toPerm π
  let O₁ := Quotient (Equiv.Perm.SameCycle.setoid π)
  let O₂ := Quotient (Equiv.Perm.SameCycle.setoid τ)
  let _instF1 : Fintype O₁ := Fintype.ofFinite O₁
  let _instF2 : Fintype O₂ := Fintype.ofFinite O₂
  rw [TauCeti.orbitCount_def, TauCeti.orbitCount_def]
  change Nat.card O₁ < Nat.card O₂
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  let f : O₂ → Finset O₁ := Quotient.lift (orbitProj π) fun _ _ h ↦ orbitProj_eq_of_sameCycle π h
  let orbFin : O₁ → Finset (Fin n) := fun o ↦
    Finset.univ.filter fun y ↦ Quotient.mk (Equiv.Perm.SameCycle.setoid π) y = o
  have hsum : ∑ o : O₁, (orbFin o).card = n := by
    trans (Finset.univ : Finset (Fin n)).card
    · exact (Finset.card_eq_sum_card_fiberwise
        (f := Quotient.mk (Equiv.Perm.SameCycle.setoid π)) fun _ _ ↦ Finset.mem_univ _).symm
    · simp
  have hmk_out : ∀ o : O₁, Quotient.mk (Equiv.Perm.SameCycle.setoid π) (Quotient.out o) = o :=
    fun o ↦ Quotient.out_eq o
  have hinter : ∀ o₁ o₂ : O₁, o₁ ≠ o₂ → ∃ q : O₂, f q = {o₁, o₂} := by
    intro o₁ o₂ hne
    have hxy : Quotient.out o₁ ≠ Quotient.out o₂ := by
      intro heq
      apply hne
      rw [← hmk_out o₁, ← hmk_out o₂, heq]
    refine ⟨Quotient.mk _ ⟨{Quotient.out o₁, Quotient.out o₂}, Finset.card_pair hxy⟩, ?_⟩
    change orbitProj π ⟨{Quotient.out o₁, Quotient.out o₂}, Finset.card_pair hxy⟩ = {o₁, o₂}
    rw [orbitProj]
    change Finset.image (Quotient.mk (Equiv.Perm.SameCycle.setoid π))
      {Quotient.out o₁, Quotient.out o₂} = {o₁, o₂}
    rw [Finset.image_insert, Finset.image_singleton, hmk_out, hmk_out]
  have hintra : ∀ o : O₁, 2 ≤ (orbFin o).card → ∃ q : O₂, f q = {o} := by
    intro o ho
    obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp ho
    simp only [orbFin, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    refine ⟨Quotient.mk _ ⟨{x, y}, Finset.card_pair hxy⟩, ?_⟩
    change orbitProj π ⟨{x, y}, Finset.card_pair hxy⟩ = {o}
    rw [orbitProj]
    change Finset.image (Quotient.mk (Equiv.Perm.SameCycle.setoid π)) {x, y} = {o}
    rw [Finset.image_insert, Finset.image_singleton, hx, hy, Finset.pair_eq_singleton]
  have himg_card_le : ∀ S : Finset (Finset O₁), (∀ p ∈ S, ∃ q : O₂, f q = p) →
      S.card ≤ Fintype.card O₂ := by
    intro S hS
    refine (Finset.card_le_card (show S ⊆ Finset.univ.image f from fun p hp ↦ ?_)).trans
      Finset.card_image_le
    obtain ⟨q, rfl⟩ := hS p hp
    exact Finset.mem_image_of_mem f (Finset.mem_univ q)
  have hpos_r : 0 < Fintype.card O₁ := by
    rw [Fintype.card_pos_iff]
    exact ⟨Quotient.mk _ ⟨0, by omega⟩⟩
  by_cases hr4 : 4 ≤ Fintype.card O₁
  · have hchoose : Fintype.card O₁ < (Fintype.card O₁).choose 2 := by
      rw [Nat.choose_two_right]
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hr4
      rw [hd]
      have hsub : 4 + d - 1 = 3 + d := by omega
      rw [hsub]
      have hmul : 2 * (4 + d + 1) ≤ (4 + d) * (3 + d) := by nlinarith
      have hdiv := Nat.div_le_div_right (c := 2) hmul
      omega
    refine lt_of_lt_of_le ?_ (himg_card_le (Finset.univ.powersetCard 2) ?_)
    · simpa [Finset.card_powersetCard, Finset.card_univ] using hchoose
    · intro p hp
      rw [Finset.mem_powersetCard] at hp
      obtain ⟨o₁, o₂, hne, rfl⟩ := Finset.card_eq_two.mp hp.2
      exact hinter o₁ o₂ hne
  · have hr_lt : Fintype.card O₁ = 1 ∨ Fintype.card O₁ = 2 ∨ Fintype.card O₁ = 3 := by omega
    rcases hr_lt with hr1 | hr2 | hr3
    · have hsub : Subsingleton O₁ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
      let x : Fin n := ⟨0, by omega⟩
      have hall : ∀ y : Fin n, π.SameCycle x y := fun y ↦
        Quotient.exact (Subsingleton.elim
          (Quotient.mk (Equiv.Perm.SameCycle.setoid π) x)
          (Quotient.mk (Equiv.Perm.SameCycle.setoid π) y))
      have hmin : 4 ≤ Function.minimalPeriod π x := by
        rw [Equiv.Perm.minimalPeriod_eq_natCard_of_forall_sameCycle π hall x, Nat.card_fin]
        omega
      let s₁ : Set.powersetCard (Fin n) 2 := ⟨{x, π x}, Finset.card_pair
        (iter_ne_of_lt_minimalPeriod π (a := 0) (b := 1)
          (lt_of_lt_of_le (by decide) hmin) (lt_of_lt_of_le (by decide) hmin) (by decide))⟩
      let s₂ : Set.powersetCard (Fin n) 2 := ⟨{x, π (π x)}, Finset.card_pair
        (iter_ne_of_lt_minimalPeriod π (a := 0) (b := 2)
          (lt_of_lt_of_le (by decide) hmin) (lt_of_lt_of_le (by decide) hmin) (by decide))⟩
      let g : O₂ → Bool := Quotient.lift (fun s ↦ decide (AdjPair π s)) fun a b hab ↦ by
        simp [adjPair_eq_of_sameCycle π hab]
      have hg1 : g (Quotient.mk _ s₁) = true := by
        simpa [g] using adjPair_succ_pair π hmin
      have hg2 : g (Quotient.mk _ s₂) = false := by
        simpa [g] using not_adjPair_sq_pair π hmin
      have h2 : (Finset.univ : Finset Bool).card ≤ Fintype.card O₂ := by
        refine (Finset.card_le_card (t := Finset.univ.image g) ?_).trans Finset.card_image_le
        intro b _
        cases b
        · exact Finset.mem_image.mpr ⟨Quotient.mk _ s₂, Finset.mem_univ _, hg2⟩
        · exact Finset.mem_image.mpr ⟨Quotient.mk _ s₁, Finset.mem_univ _, hg1⟩
      rw [Finset.card_univ, Fintype.card_bool] at h2
      omega
    · by_cases hboth : ∀ o : O₁, 2 ≤ (orbFin o).card
      · let S := insert (Finset.univ : Finset O₁)
            ((Finset.univ : Finset O₁).image fun o ↦ ({o} : Finset O₁))
        have hnot : (Finset.univ : Finset O₁) ∉
            (Finset.univ : Finset O₁).image fun o ↦ ({o} : Finset O₁) := by
          intro hmem
          obtain ⟨o, -, ho⟩ := Finset.mem_image.mp hmem
          have hcard := congrArg Finset.card ho
          simp only [Finset.card_singleton, Finset.card_univ, hr2] at hcard
          omega
        have hScard : S.card = 3 := by
          rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _
            Finset.singleton_injective, Finset.card_univ, hr2]
        have hS : ∀ p ∈ S, ∃ q : O₂, f q = p := by
          intro p hp
          rcases Finset.mem_insert.mp hp with rfl | hp'
          · obtain ⟨o₁, o₂, hne, hpair⟩ :=
              Finset.card_eq_two.mp (show (Finset.univ : Finset O₁).card = 2 by simp [hr2])
            rw [hpair]
            exact hinter o₁ o₂ hne
          · obtain ⟨o, -, rfl⟩ := Finset.mem_image.mp hp'
            exact hintra o (hboth o)
        have hle := himg_card_le S hS
        omega
      · push Not at hboth
        obtain ⟨o₀, ho₀⟩ := hboth
        have ho₁_ex : ∃ o₁ : O₁, o₁ ≠ o₀ ∧ 4 ≤ (orbFin o₁).card := by
          have herase : (Finset.univ.erase o₀ : Finset O₁).card = 1 := by
            rw [Finset.card_erase_of_mem (Finset.mem_univ o₀), Finset.card_univ, hr2]
          obtain ⟨o₁, ho₁⟩ := Finset.card_eq_one.mp herase
          have hne : o₁ ≠ o₀ := by
            have hmem : o₁ ∈ Finset.univ.erase o₀ := by rw [ho₁]; exact Finset.mem_singleton_self _
            exact (Finset.mem_erase.mp hmem).1
          have hsum' : (orbFin o₀).card + (orbFin o₁).card = n := by
            have hadd := Finset.add_sum_erase (Finset.univ : Finset O₁) (fun o ↦ (orbFin o).card)
              (Finset.mem_univ o₀)
            rw [ho₁, Finset.sum_singleton, hsum] at hadd
            omega
          exact ⟨o₁, hne, by omega⟩
        obtain ⟨o₁, hne, ho₁⟩ := ho₁_ex
        let x : Fin n := Quotient.out o₁
        have hx_o₁ : Quotient.mk (Equiv.Perm.SameCycle.setoid π) x = o₁ := hmk_out o₁
        have hmin : 4 ≤ Function.minimalPeriod π x :=
          minimalPeriod_ge_of_orbitCard π o₁ ho₁ x hx_o₁
        have hxy₀ : Quotient.out o₀ ≠ x := by
          intro heq
          apply hne.symm
          rw [← hmk_out o₀, ← hx_o₁, heq]
        let s₀ : Set.powersetCard (Fin n) 2 := ⟨{Quotient.out o₀, x}, Finset.card_pair hxy₀⟩
        let s₁ : Set.powersetCard (Fin n) 2 := ⟨{x, π x}, Finset.card_pair
          (iter_ne_of_lt_minimalPeriod π (a := 0) (b := 1)
            (lt_of_lt_of_le (by decide) hmin) (lt_of_lt_of_le (by decide) hmin) (by decide))⟩
        let s₂ : Set.powersetCard (Fin n) 2 := ⟨{x, π (π x)}, Finset.card_pair
          (iter_ne_of_lt_minimalPeriod π (a := 0) (b := 2)
            (lt_of_lt_of_le (by decide) hmin) (lt_of_lt_of_le (by decide) hmin) (by decide))⟩
        let g : O₂ → Fin 3 := Quotient.lift (fun s ↦
          if (orbitProj π s).card = 2 then 0 else if AdjPair π s then 1 else 2) fun a b hab ↦ by
            simp only [orbitProj_eq_of_sameCycle π hab, adjPair_eq_of_sameCycle π hab]
        have hg0 : g (Quotient.mk _ s₀) = 0 := by
          have hcard2 : (orbitProj π s₀).card = 2 := by
            simp [s₀, orbitProj, Finset.image_insert, Finset.image_singleton, hmk_out, hx_o₁,
              Finset.card_pair hne.symm]
          simp [g, hcard2]
        have hg1 : g (Quotient.mk _ s₁) = 1 := by
          have hmk1 : Quotient.mk (Equiv.Perm.SameCycle.setoid π) (π x) = o₁ := by
            simpa using (mk_zpow_apply_eq π 1 x).trans hx_o₁
          have hcard1 : (orbitProj π s₁).card = 1 := by
            simp [s₁, orbitProj, Finset.image_insert, Finset.image_singleton, hx_o₁, hmk1]
          have hadj1 : AdjPair π s₁ := adjPair_succ_pair π hmin
          simp [g, hcard1, hadj1]
        have hg2 : g (Quotient.mk _ s₂) = 2 := by
          have hmk2 : Quotient.mk (Equiv.Perm.SameCycle.setoid π) (π (π x)) = o₁ := by
            simpa [sq, Equiv.Perm.mul_apply] using (mk_zpow_apply_eq π 2 x).trans hx_o₁
          have hcard2 : (orbitProj π s₂).card = 1 := by
            simp [s₂, orbitProj, Finset.image_insert, Finset.image_singleton, hx_o₁, hmk2]
          have hadj2 : ¬ AdjPair π s₂ := not_adjPair_sq_pair π hmin
          simp [g, hcard2, hadj2]
        have h3 : (Finset.univ : Finset (Fin 3)).card ≤ Fintype.card O₂ := by
          refine (Finset.card_le_card (t := Finset.univ.image g) ?_).trans Finset.card_image_le
          intro i _
          fin_cases i
          · exact Finset.mem_image.mpr ⟨Quotient.mk _ s₀, Finset.mem_univ _, hg0⟩
          · exact Finset.mem_image.mpr ⟨Quotient.mk _ s₁, Finset.mem_univ _, hg1⟩
          · exact Finset.mem_image.mpr ⟨Quotient.mk _ s₂, Finset.mem_univ _, hg2⟩
        rw [Finset.card_univ, Fintype.card_fin] at h3
        omega
    · have hex : ∃ o : O₁, 2 ≤ (orbFin o).card := by
        by_contra hlt
        push Not at hlt
        have hle : ∑ o : O₁, (orbFin o).card ≤ ∑ _o : O₁, 1 :=
          Finset.sum_le_sum fun o _ ↦ Nat.lt_succ_iff.mp (hlt o)
        simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one, hsum, hr3] at hle
        omega
      obtain ⟨o₀, ho₀⟩ := hex
      let S : Finset (Finset O₁) :=
        insert ({o₀} : Finset O₁) ((Finset.univ : Finset O₁).powersetCard 2)
      have hnot : ({o₀} : Finset O₁) ∉ Finset.univ.powersetCard 2 := by
        intro hmem
        rw [Finset.mem_powersetCard] at hmem
        have h1 := hmem.2
        simp at h1
      have hScard : S.card = 4 := by
        rw [Finset.card_insert_of_notMem hnot, Finset.card_powersetCard, Finset.card_univ, hr3]
        decide
      have hS : ∀ p ∈ S, ∃ q : O₂, f q = p := by
        intro p hp
        rcases Finset.mem_insert.mp hp with rfl | hp'
        · exact hintra o₀ ho₀
        · rw [Finset.mem_powersetCard] at hp'
          obtain ⟨o₁, o₂, hne, rfl⟩ := Finset.card_eq_two.mp hp'.2
          exact hinter o₁ o₂ hne
      have hle := himg_card_le S hS
      omega

/-- For `n ≥ 4` and `σ : Equiv.Perm (Fin n)`, the characteristic polynomial of `σ` on the two-row
permutation module `M^{(n-2, 2)}` over `ℂ` equals
`∏ d ∈ (MulAction.toPerm σ).fullCycleType, (X ^ d - 1)`. -/
theorem charpoly_permutationModuleFDRep_twoRow_two_eq_ofMulAction {n : ℕ} (hn : 4 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    ((TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 2 hn)).ρ σ).charpoly =
      ((MulAction.toPerm σ :
        Equiv.Perm (Set.powersetCard (Fin n) 2)).fullCycleType.map fun d ↦
          X ^ d - 1).prod := by
  rw [FDRep.of_ρ', Representation.charpoly_permutationModule_twoRow ℂ hn σ,
    Representation.charpoly_ofMulAction]

private theorem card_fullCycleType_eq_orbitCount {α : Type*} [Fintype α] [DecidableEq α]
    (π : Equiv.Perm α) :
    π.fullCycleType.card = TauCeti.orbitCount π := by
  rw [Equiv.Perm.fullCycleType_def, ← Equiv.Perm.orbitCount_eq_card_parts_partition]

/-- For every `n ≥ 5`, the complex Specht module `S^{(n-2, 2)}` is unisingular. -/
theorem isUnisingular_spechtModuleℂ_twoRow_two {n : ℕ} (hn : 5 ≤ n) :
    IsUnisingular (TauCeti.spechtModuleℂ (Nat.Partition.twoRow n 2 (by omega))) := by
  rw [isUnisingular_iff_isRoot_charpoly]
  intro π
  rw [← Polynomial.rootMultiplicity_pos (LinearMap.charpoly_monic _).ne_zero]
  have hsplit := FDRep.charpoly_permutationModuleFDRep_twoRow_two_ℂ (by omega : 4 ≤ n) π
  have hS_ne : ((TauCeti.spechtModuleℂ (Nat.Partition.twoRow n 2 (by omega))).ρ π).charpoly ≠ 0 :=
    (LinearMap.charpoly_monic _).ne_zero
  have hM1_ne : ((TauCeti.permutationModuleFDRep (R := ℂ)
      (Nat.Partition.twoRow n 1 (by omega))).ρ π).charpoly ≠ 0 :=
    (LinearMap.charpoly_monic _).ne_zero
  have hmult := congrArg (Polynomial.rootMultiplicity (1 : ℂ)) hsplit
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hS_ne hM1_ne)] at hmult
  have hM1 : ((TauCeti.permutationModuleFDRep (R := ℂ)
      (Nat.Partition.twoRow n 1 (by omega))).ρ π).charpoly.rootMultiplicity 1 =
      TauCeti.orbitCount π := by
    rw [charpoly_permutationModuleFDRep_twoRow_one_ℂ (by omega : 2 ≤ n) π,
      rootMultiplicity_one_prod_X_pow_sub_one _ fun d hd ↦ π.partition.parts_pos hd,
      ← Equiv.Perm.orbitCount_eq_card_parts_partition]
  have hM2 : ((TauCeti.permutationModuleFDRep (R := ℂ)
      (Nat.Partition.twoRow n 2 (by omega))).ρ π).charpoly.rootMultiplicity 1 =
      TauCeti.orbitCount (MulAction.toPerm π : Equiv.Perm (Set.powersetCard (Fin n) 2)) := by
    rw [charpoly_permutationModuleFDRep_twoRow_two_eq_ofMulAction (by omega : 4 ≤ n) π,
      rootMultiplicity_one_prod_X_pow_sub_one _
        fun _ hd ↦ Equiv.Perm.pos_of_mem_fullCycleType hd,
      card_fullCycleType_eq_orbitCount]
  have hlt := orbitCount_lt_orbitCount_powersetCard_two hn π
  omega

/-- Every even permutation `σ ∈ S_n` (`n ≥ 5`) has `1` as an eigenvalue on
`S^{(2^2, 1^{n-4})} = S^{(n-2, 2)'}` (Lemma `basic_lem`). -/
theorem hasEigenvalue_one_twoTwoOnes_of_even {n : ℕ} (hn : 5 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ : Equiv.Perm.sign σ = 1) :
    Module.End.HasEigenvalue
      ((TauCeti.spechtModuleℂ (Nat.Partition.twoRow n 2 (by omega)).conjugate).ρ σ) 1 := by
  have h1 : Module.End.HasEigenvalue
      ((TauCeti.spechtModuleℂ (Nat.Partition.twoRow n 2 (by omega))).ρ σ) 1 :=
    (isUnisingular_iff_hasEigenvalue _).mp (isUnisingular_spechtModuleℂ_twoRow_two hn) σ
  exact (hasEigenvalue_conjugate_of_even _ hσ).mp h1

/-- Every permutation `σ ∈ alternatingGroup (Fin n)` (`n ≥ 5`) has `1` as an eigenvalue on
`S^{(2^2, 1^{n-4})}`. -/
theorem hasEigenvalue_one_twoTwoOnes_of_mem_alternatingGroup {n : ℕ} (hn : 5 ≤ n)
    {σ : Equiv.Perm (Fin n)} (hσ : σ ∈ alternatingGroup (Fin n)) :
    Module.End.HasEigenvalue
      ((TauCeti.spechtModuleℂ (Nat.Partition.twoRow n 2 (by omega)).conjugate).ρ σ) 1 :=
  hasEigenvalue_one_twoTwoOnes_of_even hn (Equiv.Perm.mem_alternatingGroup.mp hσ)

/-- Restriction of `S^{(2^2, 1^{n-4})}` (`n ≥ 5`) to `alternatingGroup (Fin n)` is unisingular. -/
theorem isUnisingular_resAlternating_twoTwoOnes {n : ℕ} (hn : 5 ≤ n) :
    IsUnisingular
      ((alternatingGroup (Fin n)).resFDRep
        (TauCeti.spechtModuleℂ (Nat.Partition.twoRow n 2 (by omega)).conjugate)) :=
  (isUnisingular_res_alternatingGroup_iff _).mpr fun _ hσ ↦
    hasEigenvalue_one_twoTwoOnes_of_even hn hσ


end UnisingularTwoRowTwo

/-! ### 2. Section 4.1 Reduction to `M^{(n-2,2)}` at `-1` -/

section Reduction

/-- For `n ≥ 2` and `σ : Equiv.Perm (Fin n)`, the multiplicity of `-1` as a root of the
characteristic polynomial of `σ` on `M^{(n-1, 1)}` equals `evenPartCount σ.partition`
(Lemma `std_mult`). -/
theorem rootMultiplicity_neg_one_permutationModule_twoRow_one {n : ℕ} (hn : 2 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    ((TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 1 hn)).ρ
      σ).charpoly.rootMultiplicity (-1) = evenPartCount σ.partition := by
  rw [charpoly_permutationModuleFDRep_twoRow_one_ℂ hn σ,
    rootMultiplicity_neg_one_prod_X_pow_sub_one _ fun d hd ↦ σ.partition.parts_pos hd,
    evenPartCount_def]

/-- `-1` is a root of the characteristic polynomial of `σ` on `S^{(n-2, 2)}` (`n ≥ 4`) if and only
if the multiplicity of `-1` as a root of the characteristic polynomial of `σ` on `M^{(n-2, 2)}` is
strictly greater than `evenPartCount σ.partition` (Proposition `reduction`). -/
theorem isRoot_neg_one_specht_twoRow_two_iff {n : ℕ} (hn : 4 ≤ n) (σ : Equiv.Perm (Fin n)) :
    Polynomial.IsRoot
        ((TauCeti.spechtModuleℂ (Nat.Partition.twoRow n 2 hn)).ρ σ).charpoly (-1) ↔
      evenPartCount σ.partition <
        ((TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 2 hn)).ρ
          σ).charpoly.rootMultiplicity (-1) := by
  have hS_ne : ((TauCeti.spechtModuleℂ (Nat.Partition.twoRow n 2 hn)).ρ σ).charpoly ≠ 0 :=
    (LinearMap.charpoly_monic _).ne_zero
  have hM1_ne : ((TauCeti.permutationModuleFDRep (R := ℂ)
      (Nat.Partition.twoRow n 1 (by omega))).ρ σ).charpoly ≠ 0 :=
    (LinearMap.charpoly_monic _).ne_zero
  have hmult := congrArg (Polynomial.rootMultiplicity (-1 : ℂ))
    (FDRep.charpoly_permutationModuleFDRep_twoRow_two_ℂ hn σ)
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hS_ne hM1_ne),
    rootMultiplicity_neg_one_permutationModule_twoRow_one (by omega) σ] at hmult
  rw [← Polynomial.rootMultiplicity_pos hS_ne, hmult]
  omega

/-- `-1` is an eigenvalue of `σ` on `S^{(n-2, 2)}` (`n ≥ 4`) if and only if the multiplicity of
`-1` as a root of the characteristic polynomial of `σ` on `M^{(n-2, 2)}` exceeds
`evenPartCount σ.partition` (eigenvalue form of Proposition `reduction`). -/
theorem hasEigenvalue_neg_one_specht_twoRow_two_iff {n : ℕ} (hn : 4 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    Module.End.HasEigenvalue ((TauCeti.spechtModuleℂ (Nat.Partition.twoRow n 2 hn)).ρ σ) (-1) ↔
      evenPartCount σ.partition <
        ((TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 2 hn)).ρ
          σ).charpoly.rootMultiplicity (-1) := by
  rw [Module.End.hasEigenvalue_iff_isRoot_charpoly]
  exact isRoot_neg_one_specht_twoRow_two_iff hn σ

end Reduction

/-! ### 3. Section 4.2 Tabloid Basis, Orbit Decomposition, and Example `n = 7` -/

section TabloidsAndExample

/-- The number of `(n - 2, 2)`-tabloids for `n ≥ 4` is `n.choose 2`. -/
theorem card_twoRowTabloid {n : ℕ} (hn : 4 ≤ n) :
    Nat.card (Equiv.Perm (Fin n) ⧸ TauCeti.youngSubgroup (Nat.Partition.twoRow n 2 hn)) =
      n.choose 2 := by
  rw [Nat.card_congr (Nat.Partition.twoRowTabloidEquiv n 2 hn), Set.powersetCard.card,
    Nat.card_fin]

/-- Dimension of `M^{(n-2, 2)}` over `ℂ` (`n ≥ 4`): `dim M^{(n-2, 2)} = n.choose 2`
(equation `(dim)`). -/
theorem finrank_permutationModuleFDRep_twoRow_two {n : ℕ} (hn : 4 ≤ n) :
    Module.finrank ℂ (TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 2 hn)) =
      n.choose 2 :=
  Rep.finrank_permutationModule_twoRow ℂ n 2 hn

/-- Dimension of `M^{(n-2, 2)}` over `ℚ` (`n ≥ 4`): `dim M^{(n-2, 2)} = n.choose 2`. -/
theorem finrank_permutationModuleFDRep_twoRow_two_ℚ {n : ℕ} (hn : 4 ≤ n) :
    Module.finrank ℚ (TauCeti.permutationModuleFDRep (R := ℚ) (Nat.Partition.twoRow n 2 hn)) =
      n.choose 2 :=
  Rep.finrank_permutationModule_twoRow ℚ n 2 hn

/-- For `n ≥ 4` and `σ : Equiv.Perm (Fin n)`, the multiplicity of `-1` as a root of the
characteristic polynomial of `σ` on `M^{(n-2, 2)}` counts the even cycle lengths of `σ` acting on
`Set.powersetCard (Fin n) 2`. -/
theorem rootMultiplicity_neg_one_permutationModuleFDRep_twoRow_two {n : ℕ} (hn : 4 ≤ n)
    (σ : Equiv.Perm (Fin n)) :
    ((TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow n 2 hn)).ρ
      σ).charpoly.rootMultiplicity (-1) =
      ((MulAction.toPerm σ :
        Equiv.Perm (Set.powersetCard (Fin n) 2)).fullCycleType.filter Even).card := by
  rw [charpoly_permutationModuleFDRep_twoRow_two_eq_ofMulAction hn σ,
    rootMultiplicity_neg_one_prod_X_pow_sub_one _
      fun _ hd ↦ Equiv.Perm.pos_of_mem_fullCycleType hd]

open scoped Fin.CommRing

private def cycDist {m : ℕ} (a b : Fin m) : ℕ :=
  min (b - a).val (a - b).val

private theorem cycDist_comm {m : ℕ} (a b : Fin m) : cycDist a b = cycDist b a :=
  min_comm _ _

private theorem cycDist_add_right {m : ℕ} [NeZero m] (a b c : Fin m) :
    cycDist (a + c) (b + c) = cycDist a b := by
  have h1 : b + c - (a + c) = b - a := by abel
  have h2 : a + c - (b + c) = a - b := by abel
  simp [cycDist, h1, h2]

private theorem cycDist_bounds {m : ℕ} [NeZero m] (hm : Odd m) {a b : Fin m} (hab : a ≠ b) :
    1 ≤ cycDist a b ∧ cycDist a b ≤ (m - 1) / 2 := by
  have hba_ne : (b - a).val ≠ 0 := fun h ↦
    hab (sub_eq_zero.mp (Fin.ext (by simpa using h))).symm
  have hab_ne : (a - b).val ≠ 0 := fun h ↦
    hab (sub_eq_zero.mp (Fin.ext (by simpa using h)))
  have hsum : (b - a).val + (a - b).val = m := by
    have hneg : a - b = -(b - a) := (neg_sub b a).symm
    have hlt : (b - a).val < m := (b - a).2
    rw [hneg, Fin.val_neg' (b - a), Nat.mod_eq_of_lt (by omega)]
    omega
  have h1 : 1 ≤ cycDist a b := by dsimp [cycDist]; omega
  have h2 : 2 * cycDist a b ≤ m := by dsimp [cycDist]; omega
  have hodd : 2 * cycDist a b ≠ m := by
    intro heq
    obtain ⟨k, hk⟩ := hm
    omega
  exact ⟨h1, by omega⟩

private noncomputable def pairDist {m : ℕ} (s : Set.powersetCard (Fin m) 2) : ℕ :=
  let hne : (s : Finset (Fin m)).Nonempty :=
    Finset.card_pos.mp (by rw [Set.powersetCard.mem_iff.mp s.2]; norm_num)
  cycDist ((s : Finset (Fin m)).min' hne) ((s : Finset (Fin m)).max' hne)

private theorem pairDist_eq_of_eq_pair {m : ℕ} {s : Set.powersetCard (Fin m) 2}
    {a b : Fin m} (hs : (s : Finset (Fin m)) = {a, b}) : pairDist s = cycDist a b := by
  have hne : (s : Finset (Fin m)).Nonempty :=
    Finset.card_pos.mp (by rw [Set.powersetCard.mem_iff.mp s.2]; norm_num)
  let x := (s : Finset (Fin m)).min' hne
  let y := (s : Finset (Fin m)).max' hne
  have hx_mem : x ∈ ({a, b} : Finset (Fin m)) := hs ▸ Finset.min'_mem _ hne
  have hy_mem : y ∈ ({a, b} : Finset (Fin m)) := hs ▸ Finset.max'_mem _ hne
  have hab : a ≠ b := by
    intro h
    have hc : (s : Finset (Fin m)).card = 2 := Set.powersetCard.mem_iff.mp s.2
    rw [hs, h, Finset.pair_eq_singleton, Finset.card_singleton] at hc
    omega
  have hxy : x < y := by
    by_contra hge
    have hle : x ≤ y := Finset.min'_le _ _ (Finset.max'_mem _ hne)
    have hxeq : x = y := le_antisymm hle (not_lt.mp hge)
    have ha_eq : a = x := by
      have ha_mem : a ∈ (s : Finset (Fin m)) := hs ▸ Finset.mem_insert_self a {b}
      exact le_antisymm (hxeq ▸ Finset.le_max' _ a ha_mem) (Finset.min'_le _ a ha_mem)
    have hb_eq : b = x := by
      have hb_mem : b ∈ (s : Finset (Fin m)) := hs ▸ by simp
      exact le_antisymm (hxeq ▸ Finset.le_max' _ b hb_mem) (Finset.min'_le _ b hb_mem)
    exact hab (ha_eq.trans hb_eq.symm)
  change cycDist x y = cycDist a b
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx_mem hy_mem
  rcases hx_mem with hx | hx <;> rcases hy_mem with hy | hy
  · exact absurd (hx.trans hy.symm) hxy.ne
  · rw [hx, hy]
  · rw [hx, hy, cycDist_comm]
  · exact absurd (hx.trans hy.symm) hxy.ne

private theorem exists_pair_add_of_pairDist {m : ℕ} [NeZero m] (hm : Odd m)
    (s : Set.powersetCard (Fin m) 2) :
    ∃ u : Fin m, (s : Finset (Fin m)) = {u, u + (↑(pairDist s) : Fin m)} := by
  obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp (Set.powersetCard.mem_iff.mp s.2)
  have hdist : pairDist s = cycDist a b := pairDist_eq_of_eq_pair hs
  have hbnd := cycDist_bounds hm hab
  have hm_pos : 0 < m := hm.pos
  have hlt_m : pairDist s < m := by rw [hdist]; omega
  rcases min_cases (b - a).val (a - b).val with ⟨hmin, _⟩ | ⟨hmin, _⟩
  · refine ⟨a, ?_⟩
    have hval : (b - a).val = pairDist s := by rw [hdist, cycDist, hmin]
    have hfin : b - a = (↑(pairDist s) : Fin m) := Fin.ext (by
      rw [hval, Fin.val_natCast, Nat.mod_eq_of_lt hlt_m])
    have hb_eq : b = a + (↑(pairDist s) : Fin m) := by rw [← hfin]; abel
    rw [hs, hb_eq]
  · refine ⟨b, ?_⟩
    have hval : (a - b).val = pairDist s := by rw [hdist, cycDist, hmin]
    have hfin : a - b = (↑(pairDist s) : Fin m) := Fin.ext (by
      rw [hval, Fin.val_natCast, Nat.mod_eq_of_lt hlt_m])
    have ha_eq : a = b + (↑(pairDist s) : Fin m) := by rw [← hfin]; abel
    rw [hs, ha_eq, Finset.pair_comm]

private theorem finRotate_zpow_apply {m : ℕ} [NeZero m] (k : ℤ) (x : Fin m) :
    ((finRotate m ^ k) : Equiv.Perm (Fin m)) x = x + (↑k : Fin m) := by
  induction k using Int.induction_on generalizing x with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, Equiv.Perm.mul_apply, finRotate_apply, ih]
    push_cast
    ring
  | pred k ih =>
    have hstep : ∀ y : Fin m, (finRotate m)⁻¹ y = y - 1 := by
      intro y
      apply (finRotate m).injective
      have h1 : finRotate m ((finRotate m)⁻¹ y) = y := by
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
      rw [h1, finRotate_apply]
      abel
    rw [zpow_sub_one, Equiv.Perm.mul_apply, hstep, ih]
    push_cast
    ring

private theorem smul_pair_powersetCard {α : Type*} [DecidableEq α]
    (g : Equiv.Perm α) (s : Set.powersetCard α 2) {a b : α} (hs : (s : Finset α) = {a, b}) :
    ((g • s : Set.powersetCard α 2) : Finset α) = {g a, g b} := by
  ext x
  rw [mem_smul_powersetCard_iff, hs]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | h)
    · left; rw [← h, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
    · right; rw [← h, ← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.one_apply]
  · rintro (rfl | rfl)
    · left; rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]
    · right; rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.one_apply]

private theorem cycDist_zero_natCast {m d : ℕ} [NeZero m] (hd1 : 1 ≤ d) (hd2 : d ≤ (m - 1) / 2) :
    cycDist (0 : Fin m) (↑d : Fin m) = d := by
  have hm_pos : 0 < m := NeZero.pos m
  have hd_lt : d < m := by omega
  dsimp [cycDist]
  rw [sub_zero, zero_sub]
  have hval : (↑d : Fin m).val = d := by rw [Fin.val_natCast, Nat.mod_eq_of_lt hd_lt]
  have hneg : (-(↑d : Fin m)).val = m - d := by
    rw [Fin.val_neg' (↑d : Fin m), hval, Nat.mod_eq_of_lt (by omega)]
  rw [hval, hneg]
  exact min_eq_left (by omega)

/-- For any odd natural number `m`, `finRotate m` acting on `Set.powersetCard (Fin m) 2` decomposes
into `(m - 1) / 2` cycles, each of length `m`. -/
theorem fullCycleType_powersetCard_two_finRotate_of_odd {m : ℕ} (hm : Odd m) :
    (MulAction.toPerm (finRotate m) :
      Equiv.Perm (Set.powersetCard (Fin m) 2)).fullCycleType =
      Multiset.replicate ((m - 1) / 2) m := by
  rcases Nat.lt_or_ge m 3 with hm_lt | hm3
  · obtain ⟨k, rfl⟩ := hm
    have hk0 : k = 0 := by omega
    subst hk0
    have : IsEmpty (Set.powersetCard (Fin 1) 2) := ⟨fun s ↦ by
      have hc := Finset.card_le_univ (s : Finset (Fin 1))
      rw [Set.powersetCard.mem_iff.mp s.2, Fintype.card_fin] at hc
      omega⟩
    rw [Equiv.Perm.fullCycleType_def, Equiv.Perm.parts_partition_of_isEmpty]
    rfl
  · have hm_pos : 0 < m := by omega
    have : NeZero m := ⟨hm_pos.ne'⟩
    let τ : Equiv.Perm (Set.powersetCard (Fin m) 2) := MulAction.toPerm (finRotate m)
    have hsame : ∀ s t : Set.powersetCard (Fin m) 2,
        τ.SameCycle s t ↔ pairDist s = pairDist t := by
      intro s t
      constructor
      · rintro ⟨k, rfl⟩
        rw [zpow_toPerm_powersetCard]
        obtain ⟨u, hu⟩ := exists_pair_add_of_pairDist hm s
        have hrot := smul_pair_powersetCard (finRotate m ^ k) s hu
        rw [finRotate_zpow_apply, finRotate_zpow_apply] at hrot
        rw [pairDist_eq_of_eq_pair hrot, cycDist_add_right, ← pairDist_eq_of_eq_pair hu]
      · intro hst
        obtain ⟨u₁, hu₁⟩ := exists_pair_add_of_pairDist hm s
        obtain ⟨u₂, hu₂⟩ := exists_pair_add_of_pairDist hm t
        let k : ℤ := ((u₂ - u₁ : Fin m) : ℕ)
        refine ⟨k, Subtype.ext ?_⟩
        rw [zpow_toPerm_powersetCard]
        have hrot := smul_pair_powersetCard (finRotate m ^ k) s hu₁
        have hk_fin : (↑k : Fin m) = u₂ - u₁ := by dsimp [k]; norm_cast
        rw [finRotate_zpow_apply, finRotate_zpow_apply, hk_fin] at hrot
        have h1 : u₁ + (u₂ - u₁) = u₂ := by abel
        have h2 : u₁ + (↑(pairDist s) : Fin m) + (u₂ - u₁) = u₂ + (↑(pairDist t) : Fin m) := by
          rw [hst]; abel
        rw [h1, h2] at hrot
        exact hrot.trans hu₂.symm
    rw [Equiv.Perm.fullCycleType_eq_map_card_filter τ pairDist hsame]
    trans ((Finset.Icc 1 ((m - 1) / 2)).val.map fun c ↦
      (Finset.univ.filter fun s : Set.powersetCard (Fin m) 2 ↦ pairDist s = c).card)
    · refine Multiset.map_congr (congrArg Finset.val (Finset.ext fun d ↦ ?_))
        fun c _ ↦ congrArg Finset.card (Finset.filter_congr_decidable _ _ _)
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Icc]
      constructor
      · rintro ⟨s, rfl⟩
        obtain ⟨a, b, hab, hs⟩ := Finset.card_eq_two.mp (Set.powersetCard.mem_iff.mp s.2)
        rw [pairDist_eq_of_eq_pair hs]
        exact cycDist_bounds hm hab
      · rintro ⟨hd1, hd2⟩
        have hne : (0 : Fin m) ≠ (↑d : Fin m) := by
          intro h
          have hval := congrArg Fin.val h
          rw [Fin.val_zero, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)] at hval
          omega
        refine ⟨⟨{0, (↑d : Fin m)}, Finset.card_pair hne⟩, ?_⟩
        rw [pairDist_eq_of_eq_pair rfl]
        exact cycDist_zero_natCast hd1 hd2
    have hfib : ∀ d ∈ Finset.Icc 1 ((m - 1) / 2),
        (Finset.univ.filter fun s : Set.powersetCard (Fin m) 2 ↦ pairDist s = d).card = m := by
      intro d hd
      rw [Finset.mem_Icc] at hd
      have hne_d : ∀ u : Fin m, u ≠ u + (↑d : Fin m) := by
        intro u h
        have h0 : (↑d : Fin m) = 0 := by simpa using (congrArg (· - u) h).symm
        have hv := congrArg Fin.val h0
        rw [Fin.val_zero, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
        omega
      let phi : Fin m → {s : Set.powersetCard (Fin m) 2 // pairDist s = d} := fun u ↦
        ⟨⟨{u, u + (↑d : Fin m)}, Finset.card_pair (hne_d u)⟩, by
          rw [pairDist_eq_of_eq_pair rfl]
          have h0 := cycDist_add_right (0 : Fin m) (↑d : Fin m) u
          rw [zero_add, add_comm (↑d : Fin m) u] at h0
          rw [h0]
          exact cycDist_zero_natCast hd.1 hd.2⟩
      have hbij : Function.Bijective phi := by
        constructor
        · intro u₁ u₂ hu
          have hset : ({u₁, u₁ + (↑d : Fin m)} : Finset (Fin m)) = {u₂, u₂ + (↑d : Fin m)} :=
            congrArg (fun s ↦ (s.1 : Finset (Fin m))) hu
          have hmem : u₁ ∈ ({u₂, u₂ + (↑d : Fin m)} : Finset (Fin m)) :=
            hset ▸ Finset.mem_insert_self _ _
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          rcases hmem with rfl | hu₁
          · rfl
          · have hmem2 : u₁ + (↑d : Fin m) ∈ ({u₂, u₂ + (↑d : Fin m)} : Finset (Fin m)) :=
              hset ▸ by simp
            rw [hu₁] at hmem2
            simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
            rcases hmem2 with heq | heq
            · have h2d : (↑(2 * d) : Fin m) = 0 := by
                have h' : (2 : Fin m) * (↑d : Fin m) = 0 := by
                  calc
                    (2 : Fin m) * (↑d : Fin m) = (↑d : Fin m) + (↑d : Fin m) := two_mul _
                    _ = u₂ + (↑d : Fin m) + (↑d : Fin m) - u₂ := by abel
                    _ = u₂ - u₂ := by rw [heq]
                    _ = 0 := sub_self u₂
                simpa [Nat.cast_mul] using h'
              have hv := congrArg Fin.val h2d
              rw [Fin.val_zero, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
              omega
            · have h0 : (↑d : Fin m) = 0 := by linear_combination heq
              have hv := congrArg Fin.val h0
              rw [Fin.val_zero, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
              omega
        · rintro ⟨s, hs⟩
          obtain ⟨u, hu⟩ := exists_pair_add_of_pairDist hm s
          rw [hs] at hu
          exact ⟨u, Subtype.ext (Subtype.ext hu.symm)⟩
      rw [← Fintype.card_subtype, ← Fintype.card_of_bijective hbij, Fintype.card_fin]
    have hmap : ((Finset.Icc 1 ((m - 1) / 2)).val.map fun d ↦
        (Finset.univ.filter fun s : Set.powersetCard (Fin m) 2 ↦ pairDist s = d).card) =
        (Finset.Icc 1 ((m - 1) / 2)).val.map fun _ ↦ m := by
      refine Multiset.map_congr rfl fun d hd ↦ hfib d ?_
      simpa using hd
    rw [hmap, Multiset.map_const', Finset.card_val, Nat.card_Icc, Nat.add_sub_cancel]

/-- In the `n = 7`, `λ = (5, 2)` example (`main.tex:534-586`), the three `⟨finRotate 7⟩`-orbits of
`{0, 1}`, `{0, 2}`, and `{0, 3}` in `Set.powersetCard (Fin 7) 2` each have cardinality `7`, are
pairwise disjoint, and partition `Set.powersetCard (Fin 7) 2`. -/
theorem orbits_finRotate_seven_powersetCard_two :
    let s₁ : Set.powersetCard (Fin 7) 2 := ⟨{0, 1}, Finset.card_pair (by decide)⟩
    let s₂ : Set.powersetCard (Fin 7) 2 := ⟨{0, 2}, Finset.card_pair (by decide)⟩
    let s₃ : Set.powersetCard (Fin 7) 2 := ⟨{0, 3}, Finset.card_pair (by decide)⟩
    let O := fun s : Set.powersetCard (Fin 7) 2 ↦
      MulAction.orbit (Subgroup.zpowers (finRotate 7)) s
    Nat.card (O s₁) = 7 ∧ Nat.card (O s₂) = 7 ∧ Nat.card (O s₃) = 7 ∧
      Disjoint (O s₁) (O s₂) ∧ Disjoint (O s₁) (O s₃) ∧ Disjoint (O s₂) (O s₃) ∧
      O s₁ ∪ O s₂ ∪ O s₃ = Set.univ := by
  classical
  dsimp only
  let s₁ : Set.powersetCard (Fin 7) 2 := ⟨{0, 1}, Finset.card_pair (by decide)⟩
  let s₂ : Set.powersetCard (Fin 7) 2 := ⟨{0, 2}, Finset.card_pair (by decide)⟩
  let s₃ : Set.powersetCard (Fin 7) 2 := ⟨{0, 3}, Finset.card_pair (by decide)⟩
  let O := fun s : Set.powersetCard (Fin 7) 2 ↦
    MulAction.orbit (Subgroup.zpowers (finRotate 7)) s
  have hmem_iff : ∀ s t : Set.powersetCard (Fin 7) 2,
      t ∈ O s ↔ pairDist s = pairDist t := by
    intro s t
    have horb : t ∈ O s ↔
        (MulAction.toPerm (finRotate 7) :
          Equiv.Perm (Set.powersetCard (Fin 7) 2)).SameCycle s t := by
      simp only [O, MulAction.mem_orbit_iff]
      constructor
      · rintro ⟨⟨g, hg⟩, rfl⟩
        obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        exact ⟨k, zpow_toPerm_powersetCard (finRotate 7) k s⟩
      · rintro ⟨k, rfl⟩
        exact ⟨⟨finRotate 7 ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩,
          (zpow_toPerm_powersetCard (finRotate 7) k s).symm⟩
    rw [horb]
    constructor
    · rintro ⟨k, rfl⟩
      rw [zpow_toPerm_powersetCard]
      obtain ⟨u, hu⟩ := exists_pair_add_of_pairDist (by decide : Odd 7) s
      have hrot := smul_pair_powersetCard (finRotate 7 ^ k) s hu
      rw [finRotate_zpow_apply, finRotate_zpow_apply] at hrot
      rw [pairDist_eq_of_eq_pair hrot, cycDist_add_right, ← pairDist_eq_of_eq_pair hu]
    · intro hst
      obtain ⟨u₁, hu₁⟩ := exists_pair_add_of_pairDist (by decide : Odd 7) s
      obtain ⟨u₂, hu₂⟩ := exists_pair_add_of_pairDist (by decide : Odd 7) t
      let k : ℤ := ((u₂ - u₁ : Fin 7) : ℕ)
      refine ⟨k, Subtype.ext ?_⟩
      rw [zpow_toPerm_powersetCard]
      have hrot := smul_pair_powersetCard (finRotate 7 ^ k) s hu₁
      have hk_fin : (↑k : Fin 7) = u₂ - u₁ := by dsimp [k]; norm_cast
      rw [finRotate_zpow_apply, finRotate_zpow_apply, hk_fin] at hrot
      have h1 : u₁ + (u₂ - u₁) = u₂ := by abel
      have h2 : u₁ + (↑(pairDist s) : Fin 7) + (u₂ - u₁) = u₂ + (↑(pairDist t) : Fin 7) := by
        rw [hst]; abel
      rw [h1, h2] at hrot
      exact hrot.trans hu₂.symm
  have hd1 : pairDist s₁ = 1 := by
    rw [pairDist_eq_of_eq_pair (a := (0 : Fin 7)) (b := (1 : Fin 7)) rfl]
    exact cycDist_zero_natCast (m := 7) (d := 1) (by decide) (by decide)
  have hd2 : pairDist s₂ = 2 := by
    rw [pairDist_eq_of_eq_pair (a := (0 : Fin 7)) (b := (2 : Fin 7)) rfl]
    exact cycDist_zero_natCast (m := 7) (d := 2) (by decide) (by decide)
  have hd3 : pairDist s₃ = 3 := by
    rw [pairDist_eq_of_eq_pair (a := (0 : Fin 7)) (b := (3 : Fin 7)) rfl]
    exact cycDist_zero_natCast (m := 7) (d := 3) (by decide) (by decide)
  have hcard_d : ∀ (d : ℕ) (hd1' : 1 ≤ d) (hd2' : d ≤ 3) (s : Set.powersetCard (Fin 7) 2),
      pairDist s = d → Nat.card (O s) = 7 := by
    intro d hd1' hd2' s hs
    have hset : O s = {t : Set.powersetCard (Fin 7) 2 | pairDist t = d} :=
      Set.ext fun t ↦ (hmem_iff s t).trans (by rw [Set.mem_ofPred_eq, hs, eq_comm])
    rw [hset]
    let phi : Fin 7 → {t : Set.powersetCard (Fin 7) 2 | pairDist t = d} := fun u ↦
      ⟨⟨{u, u + (↑d : Fin 7)}, Finset.card_pair (by
        intro h
        have h0 : (↑d : Fin 7) = 0 := by simpa using (congrArg (· - u) h).symm
        have hv := congrArg Fin.val h0
        rw [Fin.val_zero, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
        omega)⟩, by
        rw [Set.mem_ofPred_eq, pairDist_eq_of_eq_pair rfl]
        have h0 := cycDist_add_right (0 : Fin 7) (↑d : Fin 7) u
        rw [zero_add, add_comm (↑d : Fin 7) u] at h0
        rw [h0]
        exact cycDist_zero_natCast hd1' (by omega)⟩
    have hbij : Function.Bijective phi := by
      constructor
      · intro u₁ u₂ hu
        have hset' : ({u₁, u₁ + (↑d : Fin 7)} : Finset (Fin 7)) = {u₂, u₂ + (↑d : Fin 7)} :=
          congrArg (fun s ↦ (s.1 : Finset (Fin 7))) hu
        have hmem : u₁ ∈ ({u₂, u₂ + (↑d : Fin 7)} : Finset (Fin 7)) :=
          hset' ▸ Finset.mem_insert_self _ _
        simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with rfl | hu₁
        · rfl
        · have hmem2 : u₁ + (↑d : Fin 7) ∈ ({u₂, u₂ + (↑d : Fin 7)} : Finset (Fin 7)) :=
            hset' ▸ by simp
          rw [hu₁] at hmem2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem2
          rcases hmem2 with heq2 | heq2
          · have h2d : (↑(2 * d) : Fin 7) = 0 := by
              have h' : (2 : Fin 7) * (↑d : Fin 7) = 0 := by
                calc
                  (2 : Fin 7) * (↑d : Fin 7) = (↑d : Fin 7) + (↑d : Fin 7) := two_mul _
                  _ = u₂ + (↑d : Fin 7) + (↑d : Fin 7) - u₂ := by abel
                  _ = u₂ - u₂ := by rw [heq2]
                  _ = 0 := sub_self u₂
              simpa [Nat.cast_mul] using h'
            have hv := congrArg Fin.val h2d
            rw [Fin.val_zero, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
            omega
          · have h0 : (↑d : Fin 7) = 0 := by linear_combination heq2
            have hv := congrArg Fin.val h0
            rw [Fin.val_zero, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)] at hv
            omega
      · rintro ⟨t, ht⟩
        obtain ⟨u, hu⟩ := exists_pair_add_of_pairDist (by decide : Odd 7) t
        rw [Set.mem_ofPred_eq] at ht
        rw [ht] at hu
        exact ⟨u, Subtype.ext (Subtype.ext hu.symm)⟩
    rw [← Nat.card_congr (Equiv.ofBijective phi hbij), Nat.card_fin]
  refine ⟨hcard_d 1 (by decide) (by decide) s₁ hd1,
    hcard_d 2 (by decide) (by decide) s₂ hd2,
    hcard_d 3 (by decide) (by decide) s₃ hd3, ?_, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    intro t ht1 ht2
    rw [hmem_iff, hd1] at ht1
    rw [hmem_iff, hd2] at ht2
    omega
  · rw [Set.disjoint_left]
    intro t ht1 ht3
    rw [hmem_iff, hd1] at ht1
    rw [hmem_iff, hd3] at ht3
    omega
  · rw [Set.disjoint_left]
    intro t ht2 ht3
    rw [hmem_iff, hd2] at ht2
    rw [hmem_iff, hd3] at ht3
    omega
  · ext t
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    obtain ⟨a, b, hab, ht⟩ := Finset.card_eq_two.mp (Set.powersetCard.mem_iff.mp t.2)
    have hbnd := cycDist_bounds (by decide : Odd 7) hab
    have hdist : pairDist t = cycDist a b := pairDist_eq_of_eq_pair ht
    have h123 : pairDist t = 1 ∨ pairDist t = 2 ∨ pairDist t = 3 := by omega
    rcases h123 with h | h | h
    · left; left; rw [hmem_iff, hd1, h]
    · left; right; rw [hmem_iff, hd2, h]
    · right; rw [hmem_iff, hd3, h]

/-- For `n = 7` and `λ = (5, 2)`, the characteristic polynomial of the `7`-cycle `finRotate 7` on
`M^{(5, 2)}` over `ℂ` equals `(X ^ 7 - 1) ^ 3` (Example `main.tex:534-586`). -/
theorem charpoly_permutationModule_five_two_finRotate_seven :
    ((TauCeti.permutationModuleFDRep (R := ℂ) (Nat.Partition.twoRow 7 2 (by decide))).ρ
      (finRotate 7)).charpoly = (X ^ 7 - 1) ^ 3 := by
  rw [charpoly_permutationModuleFDRep_twoRow_two_eq_ofMulAction (by decide) (finRotate 7),
    fullCycleType_powersetCard_two_finRotate_of_odd (by decide : Odd 7)]
  simp only [show (7 - 1) / 2 = 3 by decide, Multiset.map_replicate, Multiset.prod_replicate]

/-- For `n = 7` and `λ = (5, 2)`, `dim_ℂ M^{(5, 2)} = 21` (`main.tex:535`). -/
theorem finrank_permutationModule_five_two :
    Module.finrank ℂ (TauCeti.permutationModuleFDRep (R := ℂ)
      (Nat.Partition.twoRow 7 2 (by decide))) = 21 :=
  (finrank_permutationModuleFDRep_twoRow_two (by decide : 4 ≤ 7)).trans (by decide)

end TabloidsAndExample

end Papers.arxiv_2406_16558
