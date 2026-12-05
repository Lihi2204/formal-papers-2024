module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Somphong Jitman, "Characterizations and Constructions of Linear Intersection Pairs of Cyclic
Codes over Finite Fields", arXiv:2401.02077 (v1, 2024), https://arxiv.org/abs/2401.02077v1.
Original paper copyright (c) 2024 Somphong Jitman, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See README.md. -/

public import PaperLib.NumberTheory.Cyclotomic.Coset
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import Mathlib.Algebra.CharP.CharAndCard
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Field.ZMod
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-!
# Cyclotomic Cosets and Factorization of X ^ n - 1 over Finite Fields

Formalization of Section 2.3 of Somphong Jitman, *"Characterizations and Constructions of Linear
Intersection Pairs of Cyclic Codes over Finite Fields"* (`arXiv:2401.02077v1`).

## Main declarations

* `Papers.arxiv_2401_02077.counterexample_prop_coset_part1`: explicit counterexample (`q = 2`,
  `n' = 3`, `a = 1 ∈ ZMod 3`) showing that `Nat.gcd (orderOf (q : ZMod (addOrderOf a))) q = 1`
  does not hold in general (the intended coprimality condition is `Nat.Coprime (addOrderOf a) q`).
* `Papers.arxiv_2401_02077.coprime_addOrderOf`,
  `Papers.arxiv_2401_02077.cyclotomicCoset_eq_image_range_orderOf_addOrderOf`,
  `Papers.arxiv_2401_02077.card_cyclotomicCoset_eq_orderOf`: coprimality
  `Nat.Coprime (addOrderOf a) q`, finite-range description, and cardinality
  `#(ZMod.cyclotomicCoset n' q a) = orderOf (q : ZMod (addOrderOf a))`.
* `Papers.arxiv_2401_02077.addOrderOf_eq_of_mem_cyclotomicCoset`,
  `Papers.arxiv_2401_02077.elementsOfAddOrder`,
  `Papers.arxiv_2401_02077.cyclotomicCosetsOfOrder`,
  `Papers.arxiv_2401_02077.allCyclotomicCosets`,
  `Papers.arxiv_2401_02077.card_elementsOfAddOrder`,
  `Papers.arxiv_2401_02077.card_cyclotomicCosetsOfOrder`,
  `Papers.arxiv_2401_02077.card_allCyclotomicCosets`: partitioning `ZMod n'` into
  `q`-cyclotomic cosets by additive order and counting `∑ d ∣ n', φ(d) / ord_d(q)`.
* `Papers.arxiv_2401_02077.cosetIrredPoly`,
  `Papers.arxiv_2401_02077.X_pow_sub_one_eq_prod_cosetIrredPoly`,
  `Papers.arxiv_2401_02077.X_pow_sub_one_eq_prod_by_order`,
  `Papers.arxiv_2401_02077.X_pow_prime_pow_mul_sub_one_eq_prod`: irreducible factorization of
  `X ^ n' - 1` and `X ^ (p ^ ν * n') - 1` over a finite field indexed by `q`-cyclotomic cosets in
  `ZMod n'`.

## Source correspondence

* `main.tex` (`arXiv:2401.02077v1`), Section 2.3 (lines 166–215):
  * Proposition 2.3 (`\label{prop:coset}`, lines 185–199): `counterexample_prop_coset_part1`,
    `coprime_addOrderOf`, `card_cyclotomicCoset_eq_orderOf`,
    `addOrderOf_eq_of_mem_cyclotomicCoset`, `card_cyclotomicCosetsOfOrder`,
    `card_allCyclotomicCosets`.
  * Equations `\eqref{decomZn}` and `\eqref{xn-1}` (lines 192, 209–213):
    `biUnion_allCyclotomicCosets`, `cosetIrredPoly`, `X_pow_sub_one_eq_prod_cosetIrredPoly`,
    `X_pow_sub_one_eq_prod_by_order`.

## Formalization Notes

* `main.tex` (`arXiv:2401.02077v1`), Proposition 2.3(1) (line 188):
  states `gcd(ord_{ord(a)}(q), q) = 1` instead of `gcd(ord(a), q) = 1`. Disproved at `q = 2`,
  `n' = 3`, `a = 1` by `counterexample_prop_coset_part1` and repaired in `coprime_addOrderOf` and
  `card_cyclotomicCoset_eq_orderOf`.
-/

@[expose] public section

open Finset Polynomial

namespace Papers.arxiv_2401_02077

section Proposition23

/-- Counterexample showing that the coprimality condition `gcd(ord_{ord(a)}(q), q) = 1` fails in
general: for `F = ZMod 2` (`q = 2`), `n' = 3` (coprime to `2`), and `a = (1 : ZMod 3)`, we have
`addOrderOf a = 3`, `orderOf (2 : ZMod 3) = 2`, and
`Nat.gcd (orderOf (Fintype.card (ZMod 2) : ZMod (addOrderOf a))) (Fintype.card (ZMod 2)) = 2 ≠ 1`.
-/
theorem counterexample_prop_coset_part1 :
    let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let q := Fintype.card (ZMod 2)
    let a : ZMod 3 := 1
    Nat.Coprime 3 q ∧
      Nat.gcd (orderOf (q : ZMod (addOrderOf a))) q = 2 ∧
      Nat.gcd (orderOf (q : ZMod (addOrderOf a))) q ≠ 1 := by
  refine ⟨by decide, ?_⟩
  have hord_a : addOrderOf (1 : ZMod 3) = 3 := by
    rw [← Nat.cast_one, ZMod.addOrderOf_coe 1 (by decide)]
    decide
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hord_2 : orderOf (2 : ZMod 3) = 2 := orderOf_eq_prime (by decide) (by decide)
  change Nat.gcd (orderOf ((Fintype.card (ZMod 2) : ℕ) : ZMod (addOrderOf (1 : ZMod 3))))
      (Fintype.card (ZMod 2)) = 2 ∧
    Nat.gcd (orderOf ((Fintype.card (ZMod 2) : ℕ) : ZMod (addOrderOf (1 : ZMod 3))))
      (Fintype.card (ZMod 2)) ≠ 1
  rw [hcard, hord_a]
  change Nat.gcd (orderOf (2 : ZMod 3)) 2 = 2 ∧ Nat.gcd (orderOf (2 : ZMod 3)) 2 ≠ 1
  rw [hord_2]
  decide

/-- For `[NeZero n']`, `Nat.Coprime n' q`, and `a : ZMod n'`, the additive order `addOrderOf a` is
positive and coprime to `q`. -/
theorem coprime_addOrderOf {n' q : ℕ} [NeZero n'] (hcop : Nat.Coprime n' q) (a : ZMod n') :
    0 < addOrderOf a ∧ Nat.Coprime (addOrderOf a) q := by
  have hpos : 0 < addOrderOf a :=
    addOrderOf_pos_iff.mpr ⟨n', NeZero.pos n', by simp [Function.IsPeriodicPt, Function.IsFixedPt]⟩
  have hdvd : addOrderOf a ∣ n' := by
    simpa only [Nat.card_zmod] using addOrderOf_dvd_natCard a
  exact ⟨hpos, hcop.coprime_dvd_left hdvd⟩

private lemma mul_pow_eq_mul_pow_iff_pow_mod_addOrderOf {n' q : ℕ} [NeZero n']
    (hcop : Nat.Coprime n' q) (a : ZMod n') (i j : ℕ) :
    a * (q : ZMod n') ^ i = a * (q : ZMod n') ^ j ↔
      (q : ZMod (addOrderOf a)) ^ i = (q : ZMod (addOrderOf a)) ^ j := by
  rcases Nat.eq_zero_or_pos q with rfl | hq_pos
  · have hn1 : n' = 1 := (Nat.coprime_zero_right n').mp hcop
    subst hn1
    have ha0 : a = 0 := Subsingleton.elim a 0
    subst ha0
    have hord1 : addOrderOf (0 : ZMod 1) = 1 := addOrderOf_zero
    rw [hord1]
    exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
  · have hstep : ∀ u v : ℕ, u ≤ v →
        (a * (q : ZMod n') ^ u = a * (q : ZMod n') ^ v ↔
          (q : ZMod (addOrderOf a)) ^ u = (q : ZMod (addOrderOf a)) ^ v) := by
      intro u v huv
      have hpow_le : q ^ u ≤ q ^ v := Nat.pow_le_pow_right hq_pos huv
      have hnsmul : a * (q : ZMod n') ^ v = a * (q : ZMod n') ^ u ↔ (q ^ v - q ^ u) • a = 0 := by
        rw [← Nat.cast_pow, ← Nat.cast_pow, mul_comm a, mul_comm a, ← nsmul_eq_mul,
          ← nsmul_eq_mul, eq_comm]
        constructor
        · intro h
          have hadd : q ^ u • a + (q ^ v - q ^ u) • a = q ^ u • a := by
            rw [← add_nsmul, Nat.add_sub_of_le hpow_le, h]
          exact add_left_cancel (hadd.trans (add_zero _).symm)
        · intro h
          nth_rw 1 [← Nat.add_sub_of_le hpow_le]
          rw [add_nsmul, h, add_zero]
      rw [eq_comm, hnsmul, ← addOrderOf_dvd_iff_nsmul_eq_zero, ← ZMod.natCast_eq_zero_iff,
        Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow, sub_eq_zero, eq_comm]
    rcases le_total i j with hij | hji
    · exact hstep i j hij
    · have h := hstep j i hji
      exact ⟨fun h1 ↦ (h.mp h1.symm).symm, fun h1 ↦ (h.mpr h1.symm).symm⟩

/-- Explicit range form of a `q`-cyclotomic coset: when `Nat.Coprime n' q` (`[NeZero n']`),
`ZMod.cyclotomicCoset n' q a` equals `{a * q ^ i | 0 ≤ i < orderOf (q : ZMod (addOrderOf a))}`.
-/
theorem cyclotomicCoset_eq_image_range_orderOf_addOrderOf {n' q : ℕ} [NeZero n']
    (hcop : Nat.Coprime n' q) (a : ZMod n') :
    ZMod.cyclotomicCoset n' q a =
      (Finset.range (orderOf (q : ZMod (addOrderOf a)))).image
        (fun i ↦ a * (q : ZMod n') ^ i) := by
  have ⟨hpos_a, hcop_a⟩ := coprime_addOrderOf hcop a
  have _ : NeZero (addOrderOf a) := ⟨hpos_a.ne'⟩
  have hord_pos : 0 < orderOf (q : ZMod (addOrderOf a)) := by
    rw [← ZMod.coe_unitOfCoprime q hcop_a.symm, orderOf_units]
    exact (isOfFinOrder_of_finite _).orderOf_pos
  ext x
  rw [ZMod.mem_cyclotomicCoset, Finset.mem_image]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun ⟨i, _, hi⟩ ↦ ⟨i, hi.symm⟩⟩
  refine ⟨k % orderOf (q : ZMod (addOrderOf a)),
    Finset.mem_range.mpr (Nat.mod_lt k hord_pos), ?_⟩
  rw [hk, eq_comm, mul_pow_eq_mul_pow_iff_pow_mod_addOrderOf hcop a, pow_mod_orderOf]

/-- Cardinality of a `q`-cyclotomic coset: when `Nat.Coprime n' q` (`[NeZero n']`),
`#(ZMod.cyclotomicCoset n' q a) = orderOf (q : ZMod (addOrderOf a))`. -/
theorem card_cyclotomicCoset_eq_orderOf {n' q : ℕ} [NeZero n'] (hcop : Nat.Coprime n' q)
    (a : ZMod n') :
    #(ZMod.cyclotomicCoset n' q a) = orderOf (q : ZMod (addOrderOf a)) := by
  rw [cyclotomicCoset_eq_image_range_orderOf_addOrderOf hcop a]
  have hinj : Set.InjOn (fun i : ℕ ↦ a * (q : ZMod n') ^ i)
      ↑(Finset.range (orderOf (q : ZMod (addOrderOf a)))) := by
    intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    rw [mul_pow_eq_mul_pow_iff_pow_mod_addOrderOf hcop a] at hij
    exact pow_injOn_Iio_orderOf hi hj hij
  rw [Finset.card_image_of_injOn hinj, Finset.card_range]

/-- When `Nat.Coprime n' q` (`[NeZero n']`), all elements in `ZMod.cyclotomicCoset n' q a` have
the same additive order in `ZMod n'`. -/
theorem addOrderOf_eq_of_mem_cyclotomicCoset {n' q : ℕ} [NeZero n'] (hcop : Nat.Coprime n' q)
    {a x : ZMod n'} (hx : x ∈ ZMod.cyclotomicCoset n' q a) :
    addOrderOf x = addOrderOf a := by
  obtain ⟨k, rfl⟩ := ZMod.mem_cyclotomicCoset.mp hx
  have hu : IsUnit ((q : ZMod n') ^ k) := ((ZMod.isUnit_iff_coprime q n').mpr hcop.symm).pow k
  refine addOrderOf_eq_addOrderOf_iff.mpr fun m ↦ ?_
  rw [nsmul_eq_mul, nsmul_eq_mul, ← mul_assoc, mul_comm (m : ZMod n') a,
    mul_comm (a * (m : ZMod n'))]
  exact hu.mul_right_eq_zero

/-- The set `A_d` of elements of additive order `d` in `ZMod n'`. -/
noncomputable def elementsOfAddOrder (n' d : ℕ) [NeZero n'] : Finset (ZMod n') :=
  Finset.univ.filter (fun a : ZMod n' ↦ addOrderOf a = d)

/-- Definitional unfolding of `elementsOfAddOrder`. -/
theorem elementsOfAddOrder_def (n' d : ℕ) [NeZero n'] :
    elementsOfAddOrder n' d = Finset.univ.filter (fun a : ZMod n' ↦ addOrderOf a = d) := rfl

@[simp, grind =]
theorem mem_elementsOfAddOrder {n' d : ℕ} [NeZero n'] {a : ZMod n'} :
    a ∈ elementsOfAddOrder n' d ↔ addOrderOf a = d := by
  simp [elementsOfAddOrder_def]

/-- The collection of all `q`-cyclotomic cosets in `ZMod n'`. -/
def allCyclotomicCosets (n' q : ℕ) [NeZero n'] : Finset (Finset (ZMod n')) :=
  (Finset.univ : Finset (ZMod n')).image (ZMod.cyclotomicCoset n' q)

/-- Definitional unfolding of `allCyclotomicCosets`. -/
theorem allCyclotomicCosets_def (n' q : ℕ) [NeZero n'] :
    allCyclotomicCosets n' q =
      (Finset.univ : Finset (ZMod n')).image (ZMod.cyclotomicCoset n' q) := rfl

@[simp, grind =]
theorem mem_allCyclotomicCosets {n' q : ℕ} [NeZero n'] {S : Finset (ZMod n')} :
    S ∈ allCyclotomicCosets n' q ↔ ∃ a : ZMod n', ZMod.cyclotomicCoset n' q a = S := by
  simp [allCyclotomicCosets_def]

/-- The collection of `q`-cyclotomic cosets in `ZMod n'` contained in `elementsOfAddOrder n' d`. -/
noncomputable def cyclotomicCosetsOfOrder (n' q d : ℕ) [NeZero n'] :
    Finset (Finset (ZMod n')) :=
  (elementsOfAddOrder n' d).image (ZMod.cyclotomicCoset n' q)

/-- Definitional unfolding of `cyclotomicCosetsOfOrder`. -/
theorem cyclotomicCosetsOfOrder_def (n' q d : ℕ) [NeZero n'] :
    cyclotomicCosetsOfOrder n' q d =
      (elementsOfAddOrder n' d).image (ZMod.cyclotomicCoset n' q) := rfl

@[simp, grind =]
theorem mem_cyclotomicCosetsOfOrder {n' q d : ℕ} [NeZero n'] {S : Finset (ZMod n')} :
    S ∈ cyclotomicCosetsOfOrder n' q d ↔
      ∃ a : ZMod n', addOrderOf a = d ∧ ZMod.cyclotomicCoset n' q a = S := by
  simp [cyclotomicCosetsOfOrder_def]

/-- When `Nat.Coprime n' q` (`[NeZero n']`), distinct `q`-cyclotomic cosets in `ZMod n'` are
pairwise disjoint. -/
theorem pairwiseDisjoint_allCyclotomicCosets {n' q : ℕ} [NeZero n'] (hcop : Nat.Coprime n' q) :
    ((allCyclotomicCosets n' q : Finset (Finset (ZMod n'))) :
      Set (Finset (ZMod n'))).PairwiseDisjoint id := by
  intro S₁ hS₁ S₂ hS₂ hne
  obtain ⟨a₁, rfl⟩ := mem_allCyclotomicCosets.mp (Finset.mem_coe.mp hS₁)
  obtain ⟨a₂, rfl⟩ := mem_allCyclotomicCosets.mp (Finset.mem_coe.mp hS₂)
  rcases ZMod.cyclotomicCoset_eq_or_disjoint hcop.symm a₁ a₂ with heq | hdisj
  · exact absurd heq hne
  · exact hdisj

/-- `ZMod.cyclotomicCoset`s in `cyclotomicCosetsOfOrder n' q d` are pairwise disjoint when
`Nat.Coprime n' q` (`[NeZero n']`). -/
theorem pairwiseDisjoint_cyclotomicCosetsOfOrder_elem {n' q d : ℕ} [NeZero n']
    (hcop : Nat.Coprime n' q) :
    ((cyclotomicCosetsOfOrder n' q d : Finset (Finset (ZMod n'))) :
      Set (Finset (ZMod n'))).PairwiseDisjoint id :=
  (pairwiseDisjoint_allCyclotomicCosets hcop).subset
    (Finset.image_subset_image (Finset.subset_univ _))

/-- `ZMod n'` is the disjoint union of all `q`-cyclotomic cosets in `ZMod n'`. -/
theorem biUnion_allCyclotomicCosets {n' q : ℕ} [NeZero n'] :
    (allCyclotomicCosets n' q).biUnion id = Finset.univ := by
  ext a
  simp only [Finset.mem_biUnion, mem_allCyclotomicCosets, id_eq, Finset.mem_univ, iff_true]
  exact ⟨ZMod.cyclotomicCoset n' q a, ⟨a, rfl⟩, ZMod.self_mem_cyclotomicCoset n' q a⟩

/-- When `Nat.Coprime n' q` (`[NeZero n']`), every `q`-cyclotomic coset in
`cyclotomicCosetsOfOrder n' q d` has cardinality `orderOf (q : ZMod d)`. -/
theorem card_mem_cyclotomicCosetsOfOrder {n' q d : ℕ} [NeZero n'] (hcop : Nat.Coprime n' q)
    {S : Finset (ZMod n')} (hS : S ∈ cyclotomicCosetsOfOrder n' q d) :
    S.card = orderOf (q : ZMod d) := by
  obtain ⟨a, ha, rfl⟩ := mem_cyclotomicCosetsOfOrder.mp hS
  rw [card_cyclotomicCoset_eq_orderOf hcop a, ha]

/-- When `Nat.Coprime n' q` (`[NeZero n']`), `cyclotomicCosetsOfOrder n' q d` partitions
`elementsOfAddOrder n' d`. -/
theorem biUnion_cyclotomicCosetsOfOrder {n' q d : ℕ} [NeZero n'] (hcop : Nat.Coprime n' q) :
    (cyclotomicCosetsOfOrder n' q d).biUnion id = elementsOfAddOrder n' d := by
  ext x
  simp only [Finset.mem_biUnion, mem_cyclotomicCosetsOfOrder, id_eq, mem_elementsOfAddOrder]
  constructor
  · rintro ⟨S, ⟨a, ha, rfl⟩, hx⟩
    exact (addOrderOf_eq_of_mem_cyclotomicCoset hcop hx).trans ha
  · intro hx
    exact ⟨ZMod.cyclotomicCoset n' q x, ⟨x, hx, rfl⟩, ZMod.self_mem_cyclotomicCoset n' q x⟩

private lemma addOrderOf_zmod_eq_self_iff_isUnit {d : ℕ} [NeZero d] (x : ZMod d) :
    addOrderOf x = d ↔ IsUnit x := by
  have hx_eq : ((x.val : ℕ) : ZMod d) = x := ZMod.natCast_zmod_val x
  have hord : addOrderOf x = d / Nat.gcd x.val d := by
    nth_rw 1 [← hx_eq]
    rw [ZMod.addOrderOf_coe x.val (NeZero.ne d), Nat.gcd_comm]
  rw [hord]
  nth_rw 2 [← hx_eq]
  rw [ZMod.isUnit_iff_coprime]
  have hd_pos : 0 < d := NeZero.pos d
  constructor
  · intro h
    by_contra hncop
    have hg_gt : 1 < Nat.gcd x.val d := Nat.one_lt_iff_ne_zero_and_ne_one.mpr
      ⟨(Nat.gcd_pos_of_pos_right x.val hd_pos).ne', hncop⟩
    have hlt : d / Nat.gcd x.val d < d := Nat.div_lt_self hd_pos hg_gt
    omega
  · intro hcop
    rw [hcop.gcd_eq_one, Nat.div_one]

/-- For every divisor `d` of `n'` (`[NeZero n']`), the number of elements of additive order `d` in
`ZMod n'` equals `Nat.totient d`. -/
theorem card_elementsOfAddOrder {n' d : ℕ} [NeZero n'] (hd : d ∈ n'.divisors) :
    #(elementsOfAddOrder n' d) = Nat.totient d := by
  have hd_dvd : d ∣ n' := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  obtain ⟨m, hm⟩ := hd_dvd
  have hm_pos : 0 < m := by
    by_contra hm0
    have hm_zero : m = 0 := by omega
    rw [hm_zero, mul_zero] at hm
    exact NeZero.ne n' hm
  have _ : NeZero m := ⟨hm_pos.ne'⟩
  rw [mul_comm] at hm
  subst hm
  rw [← ZMod.card_units_eq_totient d]
  refine (Finset.card_bij
    (fun (u : (ZMod d)ˣ) _ ↦ ZMod.mulScale m d (u : ZMod d))
    ?_ ?_ ?_).symm
  · intro u _
    rw [mem_elementsOfAddOrder]
    have hord_u : addOrderOf (u : ZMod d) = d :=
      (addOrderOf_zmod_eq_self_iff_isUnit (u : ZMod d)).mpr u.isUnit
    have hinj_scale : Function.Injective (ZMod.mulScaleAddHom m d) :=
      fun a b hab ↦ ZMod.mulScale_injective (by simpa only [ZMod.mulScaleAddHom_apply] using hab)
    rw [← ZMod.mulScaleAddHom_apply, addOrderOf_injective _ hinj_scale, hord_u]
  · intro u₁ _ u₂ _ hu
    exact Units.ext (ZMod.mulScale_injective hu)
  · intro y hy
    rw [mem_elementsOfAddOrder] at hy
    have hsmul : d • y = 0 := calc
      d • y = addOrderOf y • y := by rw [hy]
      _ = 0 := addOrderOf_nsmul_eq_zero y
    have hcast_y : ((y.val : ℕ) : ZMod (m * d)) = y := ZMod.natCast_zmod_val y
    rw [nsmul_eq_mul, ← hcast_y, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff] at hsmul
    obtain ⟨x, hx⟩ := hsmul
    have hx_lt : x < d := by
      have hlt : (m * d) * x < (m * d) * d := by
        calc (m * d) * x = d * y.val := hx.symm
          _ < d * (m * d) := Nat.mul_lt_mul_of_pos_left y.val_lt hd_pos
          _ = (m * d) * d := mul_comm _ _
      exact Nat.lt_of_mul_lt_mul_left hlt
    have hy_val : y.val = m * x := by
      apply Nat.eq_of_mul_eq_mul_left hd_pos
      calc d * y.val = (m * d) * x := hx
        _ = d * (m * x) := by ring
    let xd : ZMod d := (x : ZMod d)
    have hscale_eq : ZMod.mulScale m d xd = y := by
      apply ZMod.val_injective
      rw [ZMod.val_mulScale, ZMod.val_natCast_of_lt hx_lt, hy_val]
    have hord_xd : addOrderOf xd = d := by
      have hinj_scale : Function.Injective (ZMod.mulScaleAddHom m d) :=
        fun a b hab ↦ ZMod.mulScale_injective (by simpa only [ZMod.mulScaleAddHom_apply] using hab)
      rw [← hscale_eq, ← ZMod.mulScaleAddHom_apply, addOrderOf_injective _ hinj_scale] at hy
      exact hy
    obtain ⟨u, hu⟩ := (addOrderOf_zmod_eq_self_iff_isUnit xd).mp hord_xd
    exact ⟨u, Finset.mem_univ u, by rw [hu, hscale_eq]⟩

/-- When `Nat.Coprime n' q` (`[NeZero n']`) and `d ∈ n'.divisors`, `orderOf (q : ZMod d)` divides
`Nat.totient d` and the number of `q`-cyclotomic cosets in `ZMod n'` of element order `d` equals
`Nat.totient d / orderOf (q : ZMod d)`. -/
theorem card_cyclotomicCosetsOfOrder {n' q d : ℕ} [NeZero n'] (hcop : Nat.Coprime n' q)
    (hd : d ∈ n'.divisors) :
    orderOf (q : ZMod d) ∣ Nat.totient d ∧
      #(cyclotomicCosetsOfOrder n' q d) = Nat.totient d / orderOf (q : ZMod d) := by
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
  have _ : NeZero d := ⟨hd_pos.ne'⟩
  have hcop_d : Nat.Coprime d q := hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hd)
  have hord_pos : 0 < orderOf (q : ZMod d) := by
    rw [← ZMod.coe_unitOfCoprime q hcop_d.symm, orderOf_units]
    exact (isOfFinOrder_of_finite _).orderOf_pos
  have hdisj :
      ((cyclotomicCosetsOfOrder n' q d : Finset (Finset (ZMod n'))) :
        Set (Finset (ZMod n'))).PairwiseDisjoint id :=
    pairwiseDisjoint_cyclotomicCosetsOfOrder_elem hcop
  have hcard_eq :
      #(elementsOfAddOrder n' d) = #(cyclotomicCosetsOfOrder n' q d) * orderOf (q : ZMod d) := by
    rw [← biUnion_cyclotomicCosetsOfOrder hcop, Finset.card_biUnion hdisj]
    have hcongr : ∑ S ∈ cyclotomicCosetsOfOrder n' q d, #(id S) =
        ∑ _S ∈ cyclotomicCosetsOfOrder n' q d, orderOf (q : ZMod d) :=
      Finset.sum_congr rfl fun S hS ↦ card_mem_cyclotomicCosetsOfOrder hcop hS
    rw [hcongr, Finset.sum_const, smul_eq_mul]
  rw [card_elementsOfAddOrder hd] at hcard_eq
  refine ⟨⟨#(cyclotomicCosetsOfOrder n' q d), hcard_eq.trans (mul_comm _ _)⟩, ?_⟩
  rw [hcard_eq, Nat.mul_div_cancel _ hord_pos]

/-- When `[NeZero n']`, `allCyclotomicCosets n' q` is the union over `d ∈ n'.divisors` of
`cyclotomicCosetsOfOrder n' q d`. -/
theorem allCyclotomicCosets_eq_biUnion (n' q : ℕ) [NeZero n'] :
    allCyclotomicCosets n' q = n'.divisors.biUnion (fun d ↦ cyclotomicCosetsOfOrder n' q d) := by
  ext S
  simp only [mem_allCyclotomicCosets, Finset.mem_biUnion, mem_cyclotomicCosetsOfOrder]
  constructor
  · rintro ⟨a, rfl⟩
    have hdvd : addOrderOf a ∣ n' := by
      simpa only [Nat.card_zmod] using addOrderOf_dvd_natCard a
    exact ⟨addOrderOf a, Nat.mem_divisors.mpr ⟨hdvd, NeZero.ne n'⟩, a, rfl, rfl⟩
  · rintro ⟨_, _, a, _, rfl⟩
    exact ⟨a, rfl⟩

/-- The families `cyclotomicCosetsOfOrder n' q d` for `d ∈ n'.divisors` are pairwise disjoint when
`Nat.Coprime n' q` (`[NeZero n']`). -/
theorem pairwiseDisjoint_cyclotomicCosetsOfOrder {n' q : ℕ} [NeZero n']
    (hcop : Nat.Coprime n' q) :
    (n'.divisors : Set ℕ).PairwiseDisjoint (fun d ↦ cyclotomicCosetsOfOrder n' q d) := by
  intro d₁ _ d₂ _ hd12
  change Disjoint (cyclotomicCosetsOfOrder n' q d₁) (cyclotomicCosetsOfOrder n' q d₂)
  rw [Finset.disjoint_left]
  intro S hS₁ hS₂
  obtain ⟨a₁, rfl, rfl⟩ := mem_cyclotomicCosetsOfOrder.mp hS₁
  obtain ⟨a₂, ha₂, hcos⟩ := mem_cyclotomicCosetsOfOrder.mp hS₂
  have ha₁_mem : a₁ ∈ ZMod.cyclotomicCoset n' q a₂ :=
    hcos ▸ ZMod.self_mem_cyclotomicCoset n' q a₁
  exact hd12 ((addOrderOf_eq_of_mem_cyclotomicCoset hcop ha₁_mem).trans ha₂)

/-- When `Nat.Coprime n' q` (`[NeZero n']`), the number of `q`-cyclotomic cosets in `ZMod n'`
equals `∑ d ∈ n'.divisors, Nat.totient d / orderOf (q : ZMod d)`. -/
theorem card_allCyclotomicCosets {n' q : ℕ} [NeZero n'] (hcop : Nat.Coprime n' q) :
    #(allCyclotomicCosets n' q) =
      ∑ d ∈ n'.divisors, Nat.totient d / orderOf (q : ZMod d) := by
  rw [allCyclotomicCosets_eq_biUnion n' q,
    Finset.card_biUnion (pairwiseDisjoint_cyclotomicCosetsOfOrder hcop)]
  exact Finset.sum_congr rfl fun d hd ↦ (card_cyclotomicCosetsOfOrder hcop hd).2

end Proposition23

section CyclotomicFactorization

private lemma natCast_ne_zero_of_coprime_card {F : Type*} [Field F] [Fintype F] {n' : ℕ}
    (hcop : Nat.Coprime n' (Fintype.card F)) : (n' : F) ≠ 0 := by
  obtain ⟨p, hchar, ⟨s, hs⟩, hp, hcard⟩ := FiniteField.card' F
  have _ : Fact p.Prime := ⟨hp⟩
  have hps : p ∣ Fintype.card F := hcard ▸ dvd_pow_self p hs.ne'
  have hndvd : ¬ p ∣ n' := fun hd ↦ hp.not_dvd_one (hcop.symm.gcd_eq_one ▸ Nat.dvd_gcd hps hd)
  exact fun h0 ↦ hndvd ((CharP.cast_eq_zero_iff F p n').mp h0)

/-- Every finite field `F` admits a primitive `n'`-th root of unity in `AlgebraicClosure F`
whenever `Nat.Coprime n' (Fintype.card F)` (`n' ≠ 0`). -/
theorem exists_isPrimitiveRoot_algebraicClosure (F : Type*) [Field F] [Fintype F]
    {n' : ℕ} [NeZero n'] (hcop : Nat.Coprime n' (Fintype.card F)) :
    ∃ α : AlgebraicClosure F, IsPrimitiveRoot α n' := by
  have hn_ne : ((n' : ℕ) : AlgebraicClosure F) ≠ 0 := by
    simpa using (algebraMap F (AlgebraicClosure F)).injective.ne
      (natCast_ne_zero_of_coprime_card hcop)
  have _ : NeZero (n' : AlgebraicClosure F) := ⟨hn_ne⟩
  have hdeg : (Polynomial.cyclotomic n' (AlgebraicClosure F)).degree ≠ 0 :=
    (Polynomial.natDegree_pos_iff_degree_pos.mp (by
      rw [Polynomial.natDegree_cyclotomic]
      exact Nat.totient_pos.mpr (NeZero.pos n'))).ne'
  obtain ⟨α, hα⟩ := IsAlgClosed.exists_root (Polynomial.cyclotomic n' (AlgebraicClosure F)) hdeg
  exact ⟨α, (Polynomial.isRoot_cyclotomic_iff).mp hα⟩

/-- Chosen primitive `n'`-th root of unity in `AlgebraicClosure F` when
`Nat.Coprime n' (Fintype.card F)`. -/
noncomputable def chosenPrimRoot (F : Type*) [Field F] [Fintype F]
    (n' : ℕ) [NeZero n'] (hcop : Nat.Coprime n' (Fintype.card F)) : AlgebraicClosure F :=
  (exists_isPrimitiveRoot_algebraicClosure F hcop).choose

/-- `chosenPrimRoot F n' hcop` is a primitive `n'`-th root of unity. -/
theorem chosenPrimRoot_spec (F : Type*) [Field F] [Fintype F]
    (n' : ℕ) [NeZero n'] (hcop : Nat.Coprime n' (Fintype.card F)) :
    IsPrimitiveRoot (chosenPrimRoot F n' hcop) n' :=
  (exists_isPrimitiveRoot_algebraicClosure F hcop).choose_spec

/-- Canonical monic irreducible polynomial `f_S(X) ∈ F[X]` attached to a
`(Fintype.card F)`-cyclotomic coset `S ⊆ ZMod n'` when `Nat.Coprime n' (Fintype.card F)`. -/
noncomputable def cosetIrredPoly (F : Type*) [Field F] [Fintype F]
    (n' : ℕ) [NeZero n'] (hcop : Nat.Coprime n' (Fintype.card F)) (S : Finset (ZMod n')) : F[X] :=
  if hS : S.Nonempty then
    minpoly F ((chosenPrimRoot F n' hcop) ^ hS.choose.val)
  else
    1

/-- Definitional unfolding of `cosetIrredPoly`. -/
theorem cosetIrredPoly_def (F : Type*) [Field F] [Fintype F]
    (n' : ℕ) [NeZero n'] (hcop : Nat.Coprime n' (Fintype.card F)) (S : Finset (ZMod n')) :
    cosetIrredPoly F n' hcop S =
      if hS : S.Nonempty then
        minpoly F ((chosenPrimRoot F n' hcop) ^ hS.choose.val)
      else
        1 := rfl

/-- For `S ∈ allCyclotomicCosets n' (Fintype.card F)` and any `a ∈ S`, `cosetIrredPoly F n' hcop S`
equals `minpoly F ((chosenPrimRoot F n' hcop) ^ a.val)`. -/
theorem cosetIrredPoly_eq_minpoly {F : Type*} [Field F] [Fintype F]
    {n' : ℕ} [NeZero n'] (hcop : Nat.Coprime n' (Fintype.card F))
    {S : Finset (ZMod n')} (hS : S ∈ allCyclotomicCosets n' (Fintype.card F))
    {a : ZMod n'} (ha : a ∈ S) :
    cosetIrredPoly F n' hcop S = minpoly F ((chosenPrimRoot F n' hcop) ^ a.val) := by
  obtain ⟨a₀, rfl⟩ := mem_allCyclotomicCosets.mp hS
  have hne : (ZMod.cyclotomicCoset n' (Fintype.card F) a₀).Nonempty := ⟨a, ha⟩
  simp only [cosetIrredPoly, hne, ↓reduceDIte]
  have hα := chosenPrimRoot_spec F n' hcop
  have hmem0 : hne.choose ∈ ZMod.cyclotomicCoset n' (Fintype.card F) a₀ := hne.choose_spec
  have hcos : ZMod.cyclotomicCoset n' (Fintype.card F) a =
      ZMod.cyclotomicCoset n' (Fintype.card F) a₀ :=
    ZMod.cyclotomicCoset_eq_of_mem hcop.symm ha
  have hmem : hne.choose ∈ ZMod.cyclotomicCoset n' (Fintype.card F) a := hcos.symm ▸ hmem0
  exact (@ZMod.minpoly_pow_val_eq_iff_mem_cyclotomicCoset F _ _ (AlgebraicClosure F)
    _ _ _ n' _ _ hα hne.choose a).mpr hmem

/-- Over `AlgebraicClosure F`, `cosetIrredPoly F n' hcop S` splits as the product of linear factors
over the elements of the cyclotomic coset `S`. -/
theorem cosetIrredPoly_map_eq_prod {F : Type*} [Field F] [Fintype F]
    {n' : ℕ} [NeZero n'] (hcop : Nat.Coprime n' (Fintype.card F))
    {S : Finset (ZMod n')} (hS : S ∈ allCyclotomicCosets n' (Fintype.card F)) :
    (cosetIrredPoly F n' hcop S).map (algebraMap F (AlgebraicClosure F)) =
      ∏ i ∈ S, (X - C ((chosenPrimRoot F n' hcop) ^ i.val)) := by
  obtain ⟨a, rfl⟩ := mem_allCyclotomicCosets.mp hS
  have hα := chosenPrimRoot_spec F n' hcop
  rw [cosetIrredPoly_eq_minpoly hcop hS (ZMod.self_mem_cyclotomicCoset n' (Fintype.card F) a)]
  exact ZMod.map_minpoly_pow_val_eq_prod_cyclotomicCoset F hα a

/-- For every `S ∈ allCyclotomicCosets n' (Fintype.card F)`, `cosetIrredPoly F n' hcop S` is monic
and irreducible over `F`, with `natDegree = S.card`. -/
theorem cosetIrredPoly_spec {F : Type*} [Field F] [Fintype F]
    {n' : ℕ} [NeZero n'] (hcop : Nat.Coprime n' (Fintype.card F))
    {S : Finset (ZMod n')} (hS : S ∈ allCyclotomicCosets n' (Fintype.card F)) :
    (cosetIrredPoly F n' hcop S).Monic ∧
      Irreducible (cosetIrredPoly F n' hcop S) ∧
      (cosetIrredPoly F n' hcop S).natDegree = S.card := by
  obtain ⟨a, rfl⟩ := mem_allCyclotomicCosets.mp hS
  have hα := chosenPrimRoot_spec F n' hcop
  have hint : IsIntegral F ((chosenPrimRoot F n' hcop) ^ a.val) :=
    (Algebra.IsAlgebraic.isAlgebraic (R := F) _).isIntegral
  rw [cosetIrredPoly_eq_minpoly hcop hS (ZMod.self_mem_cyclotomicCoset n' (Fintype.card F) a)]
  exact ⟨minpoly.monic hint, minpoly.irreducible hint,
    ZMod.natDegree_minpoly_pow_val_eq_card_cyclotomicCoset F hα a⟩

/-- Distinct `(Fintype.card F)`-cyclotomic cosets yield distinct irreducible polynomials under
`cosetIrredPoly`. -/
theorem cosetIrredPoly_injOn {F : Type*} [Field F] [Fintype F]
    {n' : ℕ} [NeZero n'] (hcop : Nat.Coprime n' (Fintype.card F)) :
    Set.InjOn (cosetIrredPoly F n' hcop) (allCyclotomicCosets n' (Fintype.card F)) := by
  intro S₁ hS₁ S₂ hS₂ heq
  obtain ⟨a₁, rfl⟩ := mem_allCyclotomicCosets.mp (Finset.mem_coe.mp hS₁)
  obtain ⟨a₂, rfl⟩ := mem_allCyclotomicCosets.mp (Finset.mem_coe.mp hS₂)
  have hα := chosenPrimRoot_spec F n' hcop
  rw [cosetIrredPoly_eq_minpoly hcop (Finset.mem_coe.mp hS₁)
      (ZMod.self_mem_cyclotomicCoset n' (Fintype.card F) a₁),
    cosetIrredPoly_eq_minpoly hcop (Finset.mem_coe.mp hS₂)
      (ZMod.self_mem_cyclotomicCoset n' (Fintype.card F) a₂)] at heq
  have hmem := (@ZMod.minpoly_pow_val_eq_iff_mem_cyclotomicCoset F _ _ (AlgebraicClosure F)
    _ _ _ n' _ _ hα a₁ a₂).mp heq
  exact ZMod.cyclotomicCoset_eq_of_mem hcop.symm hmem

private lemma X_pow_sub_one_eq_prod_roots_zmod {E : Type*} [Field E] {n' : ℕ} [NeZero n']
    {α : E} (hα : IsPrimitiveRoot α n') :
    (X ^ n' - 1 : E[X]) = ∏ i : ZMod n', (X - C (α ^ i.val)) := by
  have hmon : (∏ i : ZMod n', (X - C (α ^ i.val))).Monic :=
    monic_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _
  have hdeg : (∏ i : ZMod n', (X - C (α ^ i.val))).natDegree = n' := by
    rw [natDegree_prod_of_monic _ _ fun _ _ ↦ monic_X_sub_C _]
    simp_rw [natDegree_X_sub_C]
    simp
  have hcop_pair : ∀ a b : ZMod n', a ≠ b →
      IsCoprime (X - C (α ^ a.val)) (X - C (α ^ b.val)) := fun a b hab ↦
    Polynomial.isCoprime_X_sub_C_of_isUnit_sub
      (isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr ((ZMod.pow_val_injective hα).ne hab)))
  obtain ⟨q, hq⟩ : (∏ i : ZMod n', (X - C (α ^ i.val))) ∣ (X ^ n' - 1 : E[X]) := by
    refine Finset.prod_dvd_of_coprime (fun a _ b _ hab ↦ hcop_pair a b hab) fun i _ ↦ ?_
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_pow, eval_X, eval_one, ← pow_mul, mul_comm,
      pow_mul, hα.pow_eq_one, one_pow, sub_self]
  have hXn_mon : (X ^ n' - 1 : E[X]).Monic := by
    simpa only [C_1] using monic_X_pow_sub_C (1 : E) (NeZero.ne n')
  have hq0 : q ≠ 0 := fun h ↦ hXn_mon.ne_zero (by simpa [h] using hq)
  have hq_deg : q.natDegree = 0 := by
    have hd := congrArg natDegree hq
    rw [← C_1, natDegree_X_pow_sub_C, natDegree_mul hmon.ne_zero hq0, hdeg] at hd
    omega
  have hq_lc : q.leadingCoeff = 1 := by
    have hlc := congrArg leadingCoeff hq
    rw [hXn_mon.leadingCoeff, leadingCoeff_mul, hmon.leadingCoeff, one_mul] at hlc
    exact hlc.symm
  have hq1 : q = 1 := by
    rw [Polynomial.eq_C_of_natDegree_eq_zero hq_deg]
    simpa [Polynomial.leadingCoeff, hq_deg] using congrArg C hq_lc
  rw [hq, hq1, mul_one]

/-- When `Nat.Coprime n' (Fintype.card F)` (`[NeZero n']`), `X ^ n' - 1 ∈ F[X]` factors as the
product of `cosetIrredPoly F n' hcop S` over all `(Fintype.card F)`-cyclotomic cosets `S` in
`ZMod n'`. -/
theorem X_pow_sub_one_eq_prod_cosetIrredPoly {F : Type*} [Field F] [Fintype F]
    {n' : ℕ} [NeZero n'] (hcop : Nat.Coprime n' (Fintype.card F)) :
    (X ^ n' - 1 : F[X]) =
      ∏ S ∈ allCyclotomicCosets n' (Fintype.card F), cosetIrredPoly F n' hcop S := by
  apply Polynomial.map_injective (algebraMap F (AlgebraicClosure F))
    (algebraMap F (AlgebraicClosure F)).injective
  have hα := chosenPrimRoot_spec F n' hcop
  rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one,
    X_pow_sub_one_eq_prod_roots_zmod hα, Polynomial.map_prod]
  have hprod_cosets :
      (∏ S ∈ allCyclotomicCosets n' (Fintype.card F),
        (cosetIrredPoly F n' hcop S).map (algebraMap F (AlgebraicClosure F))) =
      ∏ S ∈ allCyclotomicCosets n' (Fintype.card F),
        ∏ i ∈ S, (X - C ((chosenPrimRoot F n' hcop) ^ i.val)) :=
    Finset.prod_congr rfl fun S hS ↦ cosetIrredPoly_map_eq_prod hcop hS
  rw [hprod_cosets]
  change _ = ∏ S ∈ allCyclotomicCosets n' (Fintype.card F),
    ∏ i ∈ id S, (X - C ((chosenPrimRoot F n' hcop) ^ i.val))
  rw [← Finset.prod_biUnion (pairwiseDisjoint_allCyclotomicCosets hcop),
    biUnion_allCyclotomicCosets]

/-- Double-product factorization of `X ^ n' - 1 ∈ F[X]` grouped by additive order `d ∈ n'.divisors`
when `Nat.Coprime n' (Fintype.card F)` (`[NeZero n']`). -/
theorem X_pow_sub_one_eq_prod_by_order {F : Type*} [Field F] [Fintype F]
    {n' : ℕ} [NeZero n'] (hcop : Nat.Coprime n' (Fintype.card F)) :
    (X ^ n' - 1 : F[X]) =
      ∏ d ∈ n'.divisors, ∏ S ∈ cyclotomicCosetsOfOrder n' (Fintype.card F) d,
        cosetIrredPoly F n' hcop S := by
  rw [X_pow_sub_one_eq_prod_cosetIrredPoly hcop, allCyclotomicCosets_eq_biUnion,
    Finset.prod_biUnion (pairwiseDisjoint_cyclotomicCosetsOfOrder hcop)]

/-- Over a finite field `F` of characteristic `p`, for `n = p ^ ν * n'` with
`Nat.Coprime n' (Fintype.card F)` (`[NeZero n']`),
`X ^ n - 1 = ∏ S ∈ allCyclotomicCosets n' (Fintype.card F), (cosetIrredPoly F n' hcop S) ^ (p ^ ν)`.
-/
theorem X_pow_prime_pow_mul_sub_one_eq_prod {F : Type*} [Field F] [Fintype F]
    {p ν n' : ℕ} (hp : CharP F p) [NeZero n'] (hcop : Nat.Coprime n' (Fintype.card F)) :
    (X ^ (p ^ ν * n') - 1 : F[X]) =
      ∏ S ∈ allCyclotomicCosets n' (Fintype.card F),
        (cosetIrredPoly F n' hcop S) ^ (p ^ ν) := by
  have _ : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  have hpow : (X ^ n' - 1 : F[X]) ^ (p ^ ν) = X ^ (p ^ ν * n') - 1 := by
    rw [sub_pow_char_pow, one_pow, ← pow_mul, mul_comm n' (p ^ ν)]
  rw [← hpow, X_pow_sub_one_eq_prod_cosetIrredPoly hcop, Finset.prod_pow]

end CyclotomicFactorization

end Papers.arxiv_2401_02077
