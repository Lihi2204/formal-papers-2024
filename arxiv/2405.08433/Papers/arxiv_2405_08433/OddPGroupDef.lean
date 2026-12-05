module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chiara Nicotera, "On finite groups in which
   the twisted conjugacy classes of the unit element are subgroups", arXiv:2405.08433,
   https://arxiv.org/abs/2405.08433, DOI: https://doi.org/10.1007/s00013-024-02025-6. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2405_08433/README.md.
-/

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Group
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Nicotera's Odd-Prime $p$-Groups $G(n, p)$

This module formalizes the odd-prime finite $p$-groups $G(n, p)$ of nilpotency class $n \ge 2$
constructed in Section 2 of Chiara Nicotera, *"On finite groups in which the twisted conjugacy
classes of the unit element are subgroups"* (`arXiv:2405.08433`), together with the odd-prime
$(1 + p)$-adic lifting-the-exponent arithmetic, binomial power-sum congruences, structural
invariants, and power/centralizer identities needed for the proof of Theorem A under standard
Lean axioms.

For an odd prime $p$ and an integer $n \ge 2$, the group is defined as the semidirect product
$$G(n, p) = (\mathbb{Z}/p^n\mathbb{Z} \times \mathbb{Z}/p^n\mathbb{Z}) \rtimes
  (\mathbb{Z}/p^{n-1}\mathbb{Z}),$$
where the generator $x$ of $\mathbb{Z}/p^{n-1}\mathbb{Z}$ acts on the abelian base $A$ by right
conjugation $c^x = x^{-1} c x = c^{1 + p}$.

## Main declarations

* `one_add_prime_pow_prime_pow_modEq`, `nicoteraScaleUnit`, `orderOf_one_add_prime_unit`,
  `sum_pow_one_add_prime_modEq`, `sum_range_pow_one_add_prime_pow_exists`: odd-prime
  $(1 + p)$-adic congruences, order of $1 + p$ in $(\mathbb{Z}/p^n\mathbb{Z})^\times$, and
  binomial power-sum congruences avoiding external regular $p$-group machinery.
* `nicoteraAction`, `NicoteraGroup`: the semidirect product action and group $G(n, p)$.
* `NicoteraGroup.a`, `NicoteraGroup.b`, `NicoteraGroup.x`, `NicoteraGroup.baseSubgroup`,
  `NicoteraGroup.conj_inl_x`, `NicoteraGroup.conj_inl_x_zpow`,
  `NicoteraGroup.zpowers_normal_of_mem_baseSubgroup`: canonical generators, normal abelian base
  subgroup, conjugation identities, element orders, and normality of cyclic subgroups of the base.
* `NicoteraGroup.finite`, `NicoteraGroup.nat_card`, `NicoteraGroup.isPGroup`,
  `NicoteraGroup.basePowSubgroup`, `NicoteraGroup.commutator_eq`,
  `NicoteraGroup.zpowers_commutatorElement_normal`,
  `NicoteraGroup.lowerCentralSeries_top_eq`, `NicoteraGroup.isNilpotent`,
  `NicoteraGroup.nilpotencyClass_eq`, `NicoteraGroup.quotient_baseSubgroup_mulEquiv`: order
  $p^{3n - 1}$, $p$-group property, derived subgroup, lower central series, nilpotency class $n$,
  and abelian-by-cyclic quotient isomorphism.
* `NicoteraGroup.inl_mul_x_zpow_pow_prime_pow`, `NicoteraGroup.x_mul_inl_pow_prime_pow`,
  `NicoteraGroup.zpow_x_comm_dvd_of_orderOf`, `NicoteraGroup.zpow_x_comm_eq_one_of_orderOf`,
  `NicoteraGroup.centralizer_inl_le_baseSubgroup`: explicit power formulas and centralizer bounds
  for Section 2.

## Source correspondence

* `main.tex` (Section 2, lines 139–143; arithmetic and structural
  inputs for lines 146–180):
  * Construction of $G(n, p)$ (`lines 139–140`): `nicoteraAction`, `NicoteraGroup`,
    `NicoteraGroup.a`, `NicoteraGroup.b`, `NicoteraGroup.x`, `NicoteraGroup.baseSubgroup`,
    `NicoteraGroup.conj_inl_x`, `NicoteraGroup.quotient_baseSubgroup_mulEquiv`.
  * Derived subgroup, nilpotency class $n$, and normality of cyclic subgroups of $A$
    (`lines 141–142`): `NicoteraGroup.commutator_eq`, `NicoteraGroup.lowerCentralSeries_top_eq`,
    `NicoteraGroup.nilpotencyClass_eq`, `NicoteraGroup.zpowers_normal_of_mem_baseSubgroup`,
    `NicoteraGroup.zpowers_commutatorElement_normal`.
  * Power and centralizer calculations (`lines 152, 158–159, 171`):
    `NicoteraGroup.inl_mul_x_zpow_pow_prime_pow`, `NicoteraGroup.x_mul_inl_pow_prime_pow`,
    `NicoteraGroup.centralizer_inl_le_baseSubgroup`, `NicoteraGroup.zpow_x_comm_eq_one_of_orderOf`.

## Formalization Notes

None.
-/

public section

open scoped commutatorElement

namespace Papers.arxiv_2405_08433

/-! ### 1. Odd-Prime $(1 + p)$-adic Lifting and Binomial Power Sums -/

private lemma zmod_prime_pow_eq_zero_of_le {p m e : ℕ} (hle : m ≤ e) :
    ((p : ZMod (p ^ m)) ^ e) = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
  exact Nat.pow_dvd_pow p hle

/-- Odd-prime lifting-the-exponent congruence for $1 + p$: for any odd prime $p$ and
$k \in \mathbb{N}$, $(1 + p)^{p^k} \equiv 1 + p^{k + 1} \pmod{p^{k + 2}}$. -/
theorem one_add_prime_pow_prime_pow_modEq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    (1 + p) ^ (p ^ k) ≡ 1 + p ^ (k + 1) [MOD p ^ (k + 2)] := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  induction k with
  | zero => simp [Nat.ModEq]
  | succ k ih =>
    have hZ : (1 + p : ℤ) ^ (p ^ k) ≡ 1 + (p : ℤ) ^ (k + 1) [ZMOD (p : ℤ) ^ (k + 2)] := by
      exact_mod_cast ih
    obtain ⟨t, ht⟩ := Int.modEq_iff_dvd.mp hZ.symm
    set d : ℤ := (p : ℤ) ^ (k + 1) * (1 + (p : ℤ) * t)
    have hpow_int : (1 + (p : ℤ)) ^ (p ^ (k + 1)) = (d + 1) ^ p := by
      rw [pow_succ, pow_mul, add_comm d 1]
      congr 1; dsimp only [d]; linear_combination ht
    have hbin : (d + 1) ^ p = ∑ j ∈ Finset.range (p + 1), d ^ j * (p.choose j : ℤ) := by
      rw [add_pow]; exact Finset.sum_congr rfl fun j _ ↦ by simp
    rw [← ZMod.natCast_eq_natCast_iff]
    have hcast := congrArg (Int.cast (R := ZMod (p ^ (k + 3)))) (hpow_int.trans hbin)
    have hsplit :
        ∑ j ∈ Finset.range (p + 1),
            (d : ZMod (p ^ (k + 3))) ^ j * (p.choose j : ZMod (p ^ (k + 3))) =
          1 + (d : ZMod (p ^ (k + 3))) * (p : ZMod (p ^ (k + 3))) +
            (∑ j ∈ Finset.range (p - 2),
              (d : ZMod (p ^ (k + 3))) ^ (j + 2) * (p.choose (j + 2) : ZMod (p ^ (k + 3)))) +
            (d : ZMod (p ^ (k + 3))) ^ p := by
      have hr : Finset.range p = Finset.range ((p - 2) + 2) := congrArg Finset.range (by omega)
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, mul_one, hr,
        Finset.sum_range_succ', Finset.sum_range_succ']
      have hmid_rw :
          ∑ x ∈ Finset.range (p - 2), (d : ZMod (p ^ (k + 3))) ^ (x + 1 + 1) *
              (p.choose (x + 1 + 1) : ZMod (p ^ (k + 3))) =
            ∑ j ∈ Finset.range (p - 2),
              (d : ZMod (p ^ (k + 3))) ^ (j + 2) * (p.choose (j + 2) : ZMod (p ^ (k + 3))) :=
        Finset.sum_congr rfl fun j _ ↦ by rw [add_assoc]
      rw [hmid_rw]
      simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, zero_add,
        pow_one, Nat.choose_one_right]
      ring
    have hd1 : (d : ZMod (p ^ (k + 3))) * (p : ZMod (p ^ (k + 3))) =
        (p : ZMod (p ^ (k + 3))) ^ (k + 2) := by
      have hmul : (d : ZMod (p ^ (k + 3))) * (p : ZMod (p ^ (k + 3))) =
          (p : ZMod (p ^ (k + 3))) ^ (k + 2) +
            (p : ZMod (p ^ (k + 3))) ^ (k + 3) * (t : ZMod (p ^ (k + 3))) := by
        dsimp only [d]; push_cast; ring
      rw [hmul, zmod_prime_pow_eq_zero_of_le (le_refl _), zero_mul, add_zero]
    have hmid :
        ∑ j ∈ Finset.range (p - 2),
          (d : ZMod (p ^ (k + 3))) ^ (j + 2) * (p.choose (j + 2) : ZMod (p ^ (k + 3))) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj_lt : j < p - 2 := Finset.mem_range.mp hj
      obtain ⟨q, hq⟩ := Nat.Prime.dvd_choose_self hp (by omega) (by omega : j + 2 < p)
      have hpow0 := zmod_prime_pow_eq_zero_of_le (p := p) (m := k + 3)
        (by nlinarith : k + 3 ≤ (k + 1) * (j + 2) + 1)
      calc (d : ZMod (p ^ (k + 3))) ^ (j + 2) * (p.choose (j + 2) : ZMod (p ^ (k + 3)))
          = (p : ZMod (p ^ (k + 3))) ^ ((k + 1) * (j + 2) + 1) *
              ((1 + (p : ZMod (p ^ (k + 3))) * (t : ZMod (p ^ (k + 3)))) ^ (j + 2) *
                (q : ZMod (p ^ (k + 3)))) := by
            dsimp only [d]; rw [hq]; push_cast; rw [mul_pow, ← pow_mul]; ring
        _ = 0 := by rw [hpow0, zero_mul]
    have htop : (d : ZMod (p ^ (k + 3))) ^ p = 0 := by
      have hpow0 := zmod_prime_pow_eq_zero_of_le (p := p) (m := k + 3)
        (by nlinarith : k + 3 ≤ (k + 1) * p)
      calc (d : ZMod (p ^ (k + 3))) ^ p
          = (p : ZMod (p ^ (k + 3))) ^ ((k + 1) * p) *
              (1 + (p : ZMod (p ^ (k + 3))) * (t : ZMod (p ^ (k + 3)))) ^ p := by
            dsimp only [d]; push_cast; rw [mul_pow, ← pow_mul]
        _ = 0 := by rw [hpow0, zero_mul]
    have hcast' :
        (((1 + p) ^ (p ^ (k + 1)) : ℕ) : ZMod (p ^ (k + 3))) =
          ∑ j ∈ Finset.range (p + 1),
            (d : ZMod (p ^ (k + 3))) ^ j * (p.choose j : ZMod (p ^ (k + 3))) := by
      simpa [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_add,
        Int.cast_one] using hcast
    rw [hcast', hsplit, hd1, hmid, htop, add_zero, add_zero]
    push_cast; rfl

/-- Multiplicative unit $1 + p$ in $(\mathbb{Z}/p^n\mathbb{Z})^\times$, defined for all
$p, n \in \mathbb{N}$. -/
def nicoteraScaleUnit (p n : ℕ) : (ZMod (p ^ n))ˣ :=
  ZMod.unitOfCoprime (1 + p) <|
    Nat.Coprime.pow_right n (Nat.coprime_add_self_left.mpr (Nat.coprime_one_left p))

/-- Unfolding equation for `nicoteraScaleUnit`. -/
theorem nicoteraScaleUnit_def (p n : ℕ) :
    nicoteraScaleUnit p n = ZMod.unitOfCoprime (1 + p)
      (Nat.Coprime.pow_right n (Nat.coprime_add_self_left.mpr (Nat.coprime_one_left p))) := by
  rfl

/-- Coercion of `nicoteraScaleUnit p n` to `ZMod (p ^ n)` equals `1 + p`. -/
@[simp, grind =]
theorem coe_nicoteraScaleUnit (p n : ℕ) :
    ((nicoteraScaleUnit p n : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) = 1 + (p : ZMod (p ^ n)) := by
  rw [nicoteraScaleUnit_def, ZMod.coe_unitOfCoprime]
  push_cast; rfl

/-- For an odd prime $p$ and $n \ge 1$, the unit $1 + p \in (\mathbb{Z}/p^n\mathbb{Z})^\times$ has
exact multiplicative order $p^{n - 1}$. -/
theorem orderOf_one_add_prime_unit {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    orderOf (nicoteraScaleUnit p n) = p ^ (n - 1) := by
  have hpow : (nicoteraScaleUnit p n) ^ (p ^ (n - 1)) = 1 := by
    ext
    rw [Units.val_pow_eq_pow_val, coe_nicoteraScaleUnit, Units.val_one]
    have h := (one_add_prime_pow_prime_pow_modEq hp hp2 (n - 1)).of_dvd
      (Nat.pow_dvd_pow p (by omega : n ≤ n - 1 + 2))
    rw [show n - 1 + 1 = n by omega] at h
    have h1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    simpa [Nat.cast_add, Nat.cast_pow, ZMod.natCast_self, add_zero] using h1
  obtain ⟨m, hmle, hm⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hpow)
  rcases eq_or_lt_of_le hmle with rfl | hmlt
  · exact hm
  · exfalso
    have hpow2 : (nicoteraScaleUnit p n) ^ (p ^ (n - 2)) = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, hm]; exact Nat.pow_dvd_pow p (by omega)
    have hmod1 : (1 + p) ^ (p ^ (n - 2)) ≡ 1 [MOD p ^ n] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      simpa [Units.val_pow_eq_pow_val, coe_nicoteraScaleUnit] using
        congrArg (fun u : (ZMod (p ^ n))ˣ ↦ (u : ZMod (p ^ n))) hpow2
    have hmod2 : (1 + p) ^ (p ^ (n - 2)) ≡ 1 + p ^ (n - 1) [MOD p ^ n] := by
      have h := one_add_prime_pow_prime_pow_modEq hp hp2 (n - 2)
      rwa [show n - 2 + 1 = n - 1 by omega, show n - 2 + 2 = n by omega] at h
    have hpn : p ^ n ∣ p ^ (n - 1) := by
      have h := (ZMod.natCast_eq_natCast_iff (1 + p ^ (n - 1)) 1 (p ^ n)).mpr
        (hmod2.symm.trans hmod1)
      push_cast at h; rw [add_eq_left] at h
      exact (ZMod.natCast_eq_zero_iff (p ^ (n - 1)) (p ^ n)).mp (by push_cast; exact h)
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hpn
    omega

/-- For an odd prime $p$ and $n \ge 1$, $(1 + p)^{p^{n - 1}} = 1$ in
$(\mathbb{Z}/p^n\mathbb{Z})^\times$. -/
theorem nicoteraScaleUnit_pow_prime_pow {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    (nicoteraScaleUnit p n) ^ (p ^ (n - 1)) = 1 := by
  rw [← orderOf_one_add_prime_unit hp hp2 hn]; exact pow_orderOf_eq_one _

/-- For an odd prime $p$ and $n \ge 1$, $(1 + p)^{p^{n - 1}} = 1$ in $\mathbb{Z}/p^n\mathbb{Z}$. -/
theorem one_add_prime_pow_eq_one {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    (1 + (p : ZMod (p ^ n))) ^ (p ^ (n - 1)) = 1 := by
  simpa [Units.val_pow_eq_pow_val] using
    congrArg (fun u : (ZMod (p ^ n))ˣ ↦ (u : ZMod (p ^ n)))
      (nicoteraScaleUnit_pow_prime_pow hp hp2 hn)

/-- For an odd prime $p$, $n \ge 1$, and $z \in \mathbb{Z}$, $(1 + p)^z = 1$ in
$(\mathbb{Z}/p^n\mathbb{Z})^\times$ if and only if $p^{n - 1} \mid z$. -/
theorem nicoteraScaleUnit_zpow_eq_one_iff {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 1 ≤ n) (z : ℤ) :
    (nicoteraScaleUnit p n) ^ z = 1 ↔ (p ^ (n - 1) : ℤ) ∣ z := by
  rw [← orderOf_dvd_iff_zpow_eq_one, orderOf_one_add_prime_unit hp hp2 hn]
  norm_cast

/-- Coerced version of `nicoteraScaleUnit_zpow_eq_one_iff` in $\mathbb{Z}/p^n\mathbb{Z}$. -/
theorem coe_nicoteraScaleUnit_zpow_eq_one_iff {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 1 ≤ n) (z : ℤ) :
    (((nicoteraScaleUnit p n) ^ z : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) = 1 ↔
      (p ^ (n - 1) : ℤ) ∣ z := by
  rw [← Units.val_one, Units.val_inj]
  exact nicoteraScaleUnit_zpow_eq_one_iff hp hp2 hn z

/-- For an odd prime $p$, $n \ge 2$, and $z \in \mathbb{Z}$, $(1 + p)^z = 1 + p$ in
$(\mathbb{Z}/p^n\mathbb{Z})^\times$ if and only if $z \equiv 1 \pmod{p^{n - 1}}$. -/
theorem nicoteraScaleUnit_zpow_eq_self_iff {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 2 ≤ n) (z : ℤ) :
    (nicoteraScaleUnit p n) ^ z = nicoteraScaleUnit p n ↔
      z ≡ 1 [ZMOD (p ^ (n - 1) : ℤ)] := by
  have h1 : (nicoteraScaleUnit p n) ^ z = nicoteraScaleUnit p n ↔
      (nicoteraScaleUnit p n) ^ (z - 1) = 1 := by
    rw [zpow_sub, zpow_one, mul_inv_eq_one]
  rw [h1, nicoteraScaleUnit_zpow_eq_one_iff hp hp2 (by omega) (z - 1), Int.modEq_iff_dvd]
  exact ⟨fun ⟨q, hq⟩ ↦ ⟨-q, by linarith⟩, fun ⟨q, hq⟩ ↦ ⟨-q, by linarith⟩⟩

/-- Coerced version of `nicoteraScaleUnit_zpow_eq_self_iff` in $\mathbb{Z}/p^n\mathbb{Z}$. -/
theorem coe_nicoteraScaleUnit_zpow_eq_self_iff {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 2 ≤ n) (z : ℤ) :
    (((nicoteraScaleUnit p n) ^ z : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) = 1 + (p : ZMod (p ^ n)) ↔
      z ≡ 1 [ZMOD (p ^ (n - 1) : ℤ)] := by
  rw [← coe_nicoteraScaleUnit p n, Units.val_inj]
  exact nicoteraScaleUnit_zpow_eq_self_iff hp hp2 hn z

private lemma sum_range_one_add_pow_eq_sum_choose (m y : ℕ) :
    ∑ i ∈ Finset.range m, (1 + y) ^ i = ∑ j ∈ Finset.range m, m.choose (j + 1) * y ^ j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, add_comm 1 y, add_pow]
    have hshift :
        ∑ j ∈ Finset.range m, m.choose (j + 1) * y ^ j =
          ∑ j ∈ Finset.range (m + 1), m.choose (j + 1) * y ^ j := by
      rw [Finset.sum_range_succ, Nat.choose_succ_self, zero_mul, add_zero]
    simp only [one_pow, mul_one, Nat.cast_id]
    have hcomm :
        ∑ k ∈ Finset.range (m + 1), y ^ k * m.choose k =
          ∑ j ∈ Finset.range (m + 1), m.choose j * y ^ j :=
      Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
    rw [hshift, hcomm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Nat.choose_succ_succ', add_comm (m.choose j) (m.choose (j + 1))]; ring

private lemma add_two_le_pow_of_three_le {p v : ℕ} (hp3 : 3 ≤ p) (hv : 1 ≤ v) : v + 2 ≤ p ^ v := by
  induction v, hv using Nat.le_induction with
  | base => simpa using hp3
  | succ v hv ih =>
    calc v + 1 + 2 ≤ 3 * (v + 2) := by omega
      _ ≤ p * p ^ v := Nat.mul_le_mul hp3 ih
      _ = p ^ (v + 1) := (pow_succ' p v).symm

private lemma prime_pow_succ_dvd_choose_mul_prime_pow {p k j : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hj1 : 1 ≤ j) (hjk : j < p ^ k) :
    p ^ (k + 1) ∣ (p ^ k).choose (j + 1) * p ^ j := by
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hpk_pos : 0 < p ^ k := pow_pos hp.pos k
  have hchoose_eq : (j + 1) * (p ^ k).choose (j + 1) = p ^ k * (p ^ k - 1).choose j := by
    have h := Nat.add_one_mul_choose_eq (p ^ k - 1) j
    rw [Nat.sub_add_cancel hpk_pos] at h; linarith
  have h1 : (p ^ k).choose (j + 1) ≠ 0 := (Nat.choose_pos hjk).ne'
  have h2 : (p ^ k - 1).choose j ≠ 0 := (Nat.choose_pos (Nat.le_pred_of_lt hjk)).ne'
  have : Fact p.Prime := ⟨hp⟩
  have hv_le : multiplicity p (j + 1) + 1 ≤ j := by
    set v := multiplicity p (j + 1)
    by_cases hv0 : v = 0
    · omega
    · have hle : p ^ v ≤ j + 1 := Nat.le_of_dvd (Nat.succ_pos j) (pow_multiplicity_dvd p (j + 1))
      have h2le := add_two_le_pow_of_three_le hp3 (Nat.pos_of_ne_zero hv0)
      omega
  have hval_eq :
      multiplicity p (j + 1) + multiplicity p ((p ^ k).choose (j + 1)) =
        k + multiplicity p ((p ^ k - 1).choose j) := by
    rw [← Nat.multiplicity_mul (Nat.succ_ne_zero j) h1, hchoose_eq,
      Nat.multiplicity_mul hpk_pos.ne' h2, Nat.multiplicity_prime_pow]
  have hval_ge : k + 1 ≤ multiplicity p ((p ^ k).choose (j + 1) * p ^ j) := by
    rw [Nat.multiplicity_mul h1 (pow_ne_zero j hp.ne_zero), Nat.multiplicity_prime_pow]; omega
  exact (multiplicity_dvd_iff_le (mul_ne_zero h1 (pow_ne_zero j hp.ne_zero))).mpr hval_ge

/-- For an odd prime $p$, $n \ge 2$, and $\alpha \in \mathbb{N}$,
$\sum_{i=0}^{p^{n - 1} - 1} (1 + p)^{\alpha i} \equiv p^{n - 1} \pmod{p^n}$. -/
theorem sum_pow_one_add_prime_modEq {p n : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hn : 2 ≤ n) (α : ℕ) :
    ∑ i ∈ Finset.range (p ^ (n - 1)), (1 + p) ^ (α * i) ≡ p ^ (n - 1) [MOD p ^ n] := by
  have hpow_ge : 1 ≤ (1 + p) ^ α := Nat.one_le_pow α (1 + p) (by omega)
  set y : ℕ := (1 + p) ^ α - 1
  have hy_eq : 1 + y = (1 + p) ^ α := by omega
  have hp_dvd_y : p ∣ y := by
    rw [← ZMod.natCast_eq_zero_iff]
    have h1 : (1 + (p : ZMod p)) = 1 := by rw [ZMod.natCast_self, add_zero]
    have hy' := congrArg (Nat.cast (R := ZMod p)) hy_eq
    push_cast at hy'
    calc (y : ZMod p) = (1 + (p : ZMod p)) ^ α - 1 := eq_sub_of_add_eq' hy'
      _ = 0 := by rw [h1, one_pow, sub_self]
  obtain ⟨q, hq⟩ := hp_dvd_y
  have hsum :
      ∑ i ∈ Finset.range (p ^ (n - 1)), (1 + p) ^ (α * i) =
        ∑ j ∈ Finset.range (p ^ (n - 1)), (p ^ (n - 1)).choose (j + 1) * y ^ j := by
    have hrw : ∀ i ∈ Finset.range (p ^ (n - 1)), (1 + p) ^ (α * i) = (1 + y) ^ i := fun i _ ↦ by
      rw [pow_mul, hy_eq]
    rw [Finset.sum_congr rfl hrw, sum_range_one_add_pow_eq_sum_choose]
  have hm_pos : 0 < p ^ (n - 1) := pow_pos hp.pos (n - 1)
  have hdvd_tail :
      p ^ n ∣ ∑ j ∈ Finset.range (p ^ (n - 1) - 1),
        (p ^ (n - 1)).choose (j + 1 + 1) * y ^ (j + 1) := by
    refine Finset.dvd_sum fun j hj ↦ ?_
    have hj_lt : j < p ^ (n - 1) - 1 := Finset.mem_range.mp hj
    have h1 := prime_pow_succ_dvd_choose_mul_prime_pow hp hp2 (by omega : 1 ≤ j + 1)
      (by omega : j + 1 < p ^ (n - 1))
    rw [show n - 1 + 1 = n by omega] at h1
    rw [show y ^ (j + 1) = p ^ (j + 1) * q ^ (j + 1) by rw [hq, mul_pow], ← mul_assoc]
    exact dvd_mul_of_dvd_left h1 _
  obtain ⟨r, hr⟩ := hdvd_tail
  have hrange : Finset.range (p ^ (n - 1)) = Finset.range ((p ^ (n - 1) - 1) + 1) :=
    congrArg Finset.range (Nat.sub_add_cancel hm_pos).symm
  rw [hsum, hrange, Finset.sum_range_succ']
  simp only [pow_zero, mul_one]
  rw [hr, add_comm, Nat.ModEq]
  simp [Nat.add_mul_mod_self_left]

/-- For an odd prime $p$ and $k \in \mathbb{N}$, there exists $l \in \mathbb{N}$ such that
$\sum_{i=0}^{p^k - 1} (1 + p)^i = (1 + l p) p^k$. -/
theorem sum_range_pow_one_add_prime_pow_exists {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) :
    ∃ l : ℕ, ∑ i ∈ Finset.range (p ^ k), (1 + p) ^ i = (1 + l * p) * p ^ k := by
  set S : ℕ := ∑ i ∈ Finset.range (p ^ k), (1 + p) ^ i
  have hgeom : (S : ℤ) * (p : ℤ) = (1 + (p : ℤ)) ^ (p ^ k) - 1 := by
    simpa [S, add_sub_cancel_left] using geom_sum_mul (1 + (p : ℤ)) (p ^ k)
  have hmod : (1 + (p : ℤ)) ^ (p ^ k) ≡ 1 + (p : ℤ) ^ (k + 1) [ZMOD (p : ℤ) ^ (k + 2)] := by
    exact_mod_cast one_add_prime_pow_prime_pow_modEq hp hp2 k
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp hmod.symm
  have hm' : (S : ℤ) * (p : ℤ) - (p : ℤ) ^ (k + 1) = (p : ℤ) ^ (k + 2) * m := by
    linear_combination hm + hgeom
  have hS_int : (S : ℤ) = (1 + m * (p : ℤ)) * (p : ℤ) ^ k := by
    apply mul_right_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero)
    calc (S : ℤ) * (p : ℤ) = (p : ℤ) ^ (k + 1) + (p : ℤ) ^ (k + 2) * m := by linarith
      _ = (1 + m * (p : ℤ)) * (p : ℤ) ^ k * (p : ℤ) := by rw [pow_succ, pow_succ]; ring
  have hS_ge : p ^ k ≤ S := by
    calc p ^ k = ∑ _ ∈ Finset.range (p ^ k), 1 := by simp
      _ ≤ S := Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow i (1 + p) (by omega)
  have hm_nonneg : 0 ≤ m := by
    have hle : 1 * (p : ℤ) ^ k ≤ (1 + m * (p : ℤ)) * (p : ℤ) ^ k := by
      rw [one_mul, ← hS_int]; exact_mod_cast hS_ge
    have h1 := le_of_mul_le_mul_right hle (pow_pos (Nat.cast_pos.mpr hp.pos : (0 : ℤ) < p) k)
    exact nonneg_of_mul_nonneg_left (by linarith) (Nat.cast_pos.mpr hp.pos)
  refine ⟨m.toNat, ?_⟩
  have hm_eq : (m.toNat : ℤ) = m := Int.toNat_of_nonneg hm_nonneg
  exact_mod_cast (by rw [hm_eq]; exact hS_int : (S : ℤ) = (1 + (m.toNat : ℤ) * p) * p ^ k)

/-! ### 2. Construction of $G(n, p)$, Generators, Base Subgroup, and Conjugation -/

private def prodScaleMulAut {m : ℕ} (u : (ZMod m)ˣ) :
    MulAut (Multiplicative (ZMod m × ZMod m)) where
  toFun c := Multiplicative.ofAdd
    ((u : ZMod m) * (Multiplicative.toAdd c).1, (u : ZMod m) * (Multiplicative.toAdd c).2)
  invFun c := Multiplicative.ofAdd
    (((u⁻¹ : (ZMod m)ˣ) : ZMod m) * (Multiplicative.toAdd c).1,
     ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * (Multiplicative.toAdd c).2)
  left_inv c := by apply Multiplicative.toAdd.injective; ext <;> simp [← mul_assoc]
  right_inv c := by apply Multiplicative.toAdd.injective; ext <;> simp [← mul_assoc]
  map_mul' _ _ := by apply Multiplicative.toAdd.injective; ext <;> simp [mul_add]

private def prodScaleAutHom (m : ℕ) :
    (ZMod m)ˣ →* MulAut (Multiplicative (ZMod m × ZMod m)) where
  toFun := prodScaleMulAut
  map_one' := by ext c <;> simp [prodScaleMulAut]
  map_mul' _ _ := by ext c <;> simp [prodScaleMulAut, mul_assoc]

private def nicoteraUnitLiftHom (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    {g : ℤ →+ Additive (ZMod (p ^ n))ˣ // g (p ^ (n - 1) : ℤ) = 0} :=
  ⟨zmultiplesHom (Additive (ZMod (p ^ n))ˣ) (Additive.ofMul (nicoteraScaleUnit p n)⁻¹), by
    have hpow : ((nicoteraScaleUnit p n)⁻¹) ^ (p ^ (n - 1)) = 1 := by
      rw [inv_pow, nicoteraScaleUnit_pow_prime_pow Fact.out hp2 (by omega), inv_one]
    have hz : ((p : ℤ) ^ (n - 1)) = ((p ^ (n - 1) : ℕ) : ℤ) := by norm_cast
    rw [zmultiplesHom_apply, hz, natCast_zsmul, ← ofMul_pow, hpow, ofMul_one]⟩

private def nicoteraUnitLift (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    Multiplicative (ZMod (p ^ (n - 1))) →* (ZMod (p ^ n))ˣ :=
  (ZMod.lift (p ^ (n - 1)) (nicoteraUnitLiftHom p n hp2 hn)).toMultiplicativeLeft

private lemma nicoteraUnitLift_ofAdd_intCast (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    (z : ℤ) :
    nicoteraUnitLift p n hp2 hn (Multiplicative.ofAdd (z : ZMod (p ^ (n - 1)))) =
      (nicoteraScaleUnit p n) ^ (-z) := by
  have h := congrArg Additive.toMul (ZMod.lift_coe (p ^ (n - 1)) (nicoteraUnitLiftHom p n hp2 hn) z)
  calc nicoteraUnitLift p n hp2 hn (Multiplicative.ofAdd (z : ZMod (p ^ (n - 1))))
      = Additive.toMul (ZMod.lift (p ^ (n - 1)) (nicoteraUnitLiftHom p n hp2 hn)
          (z : ZMod (p ^ (n - 1)))) := rfl
    _ = ((nicoteraScaleUnit p n)⁻¹) ^ z := by
        rw [h]; simp [nicoteraUnitLiftHom]
    _ = (nicoteraScaleUnit p n) ^ (-z) := by rw [inv_zpow, zpow_neg]

/-- Conjugation action $\mathbb{Z}/p^{n-1}\mathbb{Z} \to
\mathrm{Aut}(\mathbb{Z}/p^n\mathbb{Z} \times \mathbb{Z}/p^n\mathbb{Z})$ sending `ofAdd k` to
multiplication by $(1 + p)^{-\mathrm{cast}(k)}$, so that right conjugation by `inr (ofAdd 1)`
raises elements of the base to the $(1 + p)$-th power. -/
def nicoteraAction (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    Multiplicative (ZMod (p ^ (n - 1))) →*
      MulAut (Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) :=
  (prodScaleAutHom (p ^ n)).comp (nicoteraUnitLift p n hp2 hn)

/-- Evaluation of `nicoteraAction` at arbitrary elements `y` and `c`. -/
@[simp, grind =]
theorem nicoteraAction_apply (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    (y : Multiplicative (ZMod (p ^ (n - 1))))
    (c : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) :
    nicoteraAction p n hp2 hn y c =
      Multiplicative.ofAdd
        ((((nicoteraScaleUnit p n ^ (-(ZMod.cast (Multiplicative.toAdd y) : ℤ)) :
              (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * (Multiplicative.toAdd c).1),
         (((nicoteraScaleUnit p n ^ (-(ZMod.cast (Multiplicative.toAdd y) : ℤ)) :
              (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * (Multiplicative.toAdd c).2)) := by
  have hy : y = Multiplicative.ofAdd
      ((ZMod.cast (Multiplicative.toAdd y) : ℤ) : ZMod (p ^ (n - 1))) := by
    rw [ZMod.intCast_zmod_cast, ofAdd_toAdd]
  conv_lhs => rw [hy]
  change prodScaleMulAut (nicoteraUnitLift p n hp2 hn
      (Multiplicative.ofAdd ((ZMod.cast (Multiplicative.toAdd y) : ℤ) : ZMod (p ^ (n - 1))))) c = _
  rw [nicoteraUnitLift_ofAdd_intCast]; rfl

/-- Evaluation of `nicoteraAction` at an integer residue `z : ZMod (p ^ (n - 1))`. -/
theorem nicoteraAction_ofAdd_intCast (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    (z : ℤ) (v : ZMod (p ^ n) × ZMod (p ^ n)) :
    nicoteraAction p n hp2 hn (Multiplicative.ofAdd (z : ZMod (p ^ (n - 1))))
        (Multiplicative.ofAdd v) =
      Multiplicative.ofAdd
        ((((nicoteraScaleUnit p n ^ (-z) : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * v.1),
         (((nicoteraScaleUnit p n ^ (-z) : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * v.2)) := by
  change prodScaleMulAut
      (nicoteraUnitLift p n hp2 hn (Multiplicative.ofAdd (z : ZMod (p ^ (n - 1)))))
      (Multiplicative.ofAdd v) = _
  rw [nicoteraUnitLift_ofAdd_intCast]; rfl

/-- Evaluation of `nicoteraAction` on `Multiplicative.ofAdd` coordinates. -/
theorem nicoteraAction_ofAdd (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    (k : ZMod (p ^ (n - 1))) (v : ZMod (p ^ n) × ZMod (p ^ n)) :
    nicoteraAction p n hp2 hn (Multiplicative.ofAdd k) (Multiplicative.ofAdd v) =
      Multiplicative.ofAdd
        ((((nicoteraScaleUnit p n ^ (-(ZMod.cast k : ℤ)) : (ZMod (p ^ n))ˣ) :
              ZMod (p ^ n)) * v.1),
         (((nicoteraScaleUnit p n ^ (-(ZMod.cast k : ℤ)) : (ZMod (p ^ n))ˣ) :
              ZMod (p ^ n)) * v.2)) := by
  simp

/-- Evaluating `nicoteraAction` at the generator `ofAdd 1` scales by `(1 + p)⁻¹`. -/
theorem nicoteraAction_ofAdd_one (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    (c : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) :
    nicoteraAction p n hp2 hn (Multiplicative.ofAdd 1) c =
      Multiplicative.ofAdd
        ((((nicoteraScaleUnit p n)⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) *
            (Multiplicative.toAdd c).1,
         (((nicoteraScaleUnit p n)⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) *
            (Multiplicative.toAdd c).2) := by
  simpa [ofAdd_toAdd] using nicoteraAction_ofAdd_intCast p n hp2 hn 1 (Multiplicative.toAdd c)

private lemma mul_prod_eq_pow_add_one {m : ℕ} (k : ℕ) (c : Multiplicative (ZMod m × ZMod m)) :
    c ^ k = Multiplicative.ofAdd ((k : ZMod m) * (Multiplicative.toAdd c).1,
      (k : ZMod m) * (Multiplicative.toAdd c).2) := by
  apply Multiplicative.toAdd.injective; rw [toAdd_pow, toAdd_ofAdd]; ext <;> simp [nsmul_eq_mul]

private lemma zpow_prod_eq_zcast {m : ℕ} (z : ℤ) (c : Multiplicative (ZMod m × ZMod m)) :
    c ^ z = Multiplicative.ofAdd ((z : ZMod m) * (Multiplicative.toAdd c).1,
      (z : ZMod m) * (Multiplicative.toAdd c).2) := by
  apply Multiplicative.toAdd.injective; rw [toAdd_zpow, toAdd_ofAdd]; ext <;> simp [zsmul_eq_mul]

/-- Evaluating `nicoteraAction` at `ofAdd (-1)` raises elements of the base to the $(1 + p)$-th
power. -/
theorem nicoteraAction_ofAdd_neg_one (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    (c : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) :
    nicoteraAction p n hp2 hn (Multiplicative.ofAdd (-1)) c = c ^ (1 + p) := by
  have h := nicoteraAction_ofAdd_intCast p n hp2 hn (-1) (Multiplicative.toAdd c)
  rw [ofAdd_toAdd, Int.cast_neg, Int.cast_one, neg_neg, zpow_one, coe_nicoteraScaleUnit] at h
  rw [h, mul_prod_eq_pow_add_one (1 + p) c]
  push_cast; rfl

/-- Inverse of `nicoteraAction` at `ofAdd 1` raises elements of the base to the $(1 + p)$-th
power. -/
theorem inv_nicoteraAction_ofAdd_one (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    (c : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) :
    (nicoteraAction p n hp2 hn (Multiplicative.ofAdd 1))⁻¹ c = c ^ (1 + p) := by
  rw [← map_inv, ← ofAdd_neg, nicoteraAction_ofAdd_neg_one]

/-- **Nicotera odd-prime group**
$G(n, p) = (\mathbb{Z}/p^n\mathbb{Z} \times \mathbb{Z}/p^n\mathbb{Z}) \rtimes
(\mathbb{Z}/p^{n-1}\mathbb{Z})$ for an odd prime $p$ and integer $n \ge 2$. -/
abbrev NicoteraGroup (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) : Type :=
  Multiplicative (ZMod (p ^ n) × ZMod (p ^ n)) ⋊[nicoteraAction p n hp2 hn]
    Multiplicative (ZMod (p ^ (n - 1)))

namespace NicoteraGroup

section Basic

/-- First canonical generator $a = ((1, 0), 0)$ of the abelian base subgroup of $G(n, p)$. -/
def a (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) : NicoteraGroup p n hp2 hn :=
  SemidirectProduct.inl (Multiplicative.ofAdd (1, 0))

/-- Unfolding equation for `NicoteraGroup.a`. -/
theorem a_def (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    a p n hp2 hn = SemidirectProduct.inl (Multiplicative.ofAdd (1, 0)) := by rfl

/-- Left coordinate of `NicoteraGroup.a`. -/
@[simp, grind =]
theorem left_a (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    (a p n hp2 hn).left = Multiplicative.ofAdd ((1 : ZMod (p ^ n)), (0 : ZMod (p ^ n))) := by rfl

/-- Right coordinate of `NicoteraGroup.a`. -/
@[simp, grind =]
theorem right_a (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    (a p n hp2 hn).right = 1 := by rfl

/-- Second canonical generator $b = ((0, 1), 0)$ of the abelian base subgroup of $G(n, p)$. -/
def b (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) : NicoteraGroup p n hp2 hn :=
  SemidirectProduct.inl (Multiplicative.ofAdd (0, 1))

/-- Unfolding equation for `NicoteraGroup.b`. -/
theorem b_def (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    b p n hp2 hn = SemidirectProduct.inl (Multiplicative.ofAdd (0, 1)) := by rfl

/-- Left coordinate of `NicoteraGroup.b`. -/
@[simp, grind =]
theorem left_b (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    (b p n hp2 hn).left = Multiplicative.ofAdd ((0 : ZMod (p ^ n)), (1 : ZMod (p ^ n))) := by rfl

/-- Right coordinate of `NicoteraGroup.b`. -/
@[simp, grind =]
theorem right_b (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    (b p n hp2 hn).right = 1 := by rfl

/-- Canonical acting generator $x = ((0, 0), 1)$ of order $p^{n - 1}$ in $G(n, p)$. -/
def x (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) : NicoteraGroup p n hp2 hn :=
  SemidirectProduct.inr (Multiplicative.ofAdd 1)

/-- Unfolding equation for `NicoteraGroup.x`. -/
theorem x_def (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    x p n hp2 hn = SemidirectProduct.inr (Multiplicative.ofAdd 1) := by rfl

/-- Left coordinate of `NicoteraGroup.x`. -/
@[simp, grind =]
theorem left_x (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    (x p n hp2 hn).left = 1 := by rfl

/-- Right coordinate of `NicoteraGroup.x`. -/
@[simp, grind =]
theorem right_x (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    (x p n hp2 hn).right = Multiplicative.ofAdd (1 : ZMod (p ^ (n - 1))) := by rfl

/-- Normal abelian base subgroup $A \simeq \mathbb{Z}/p^n\mathbb{Z} \times \mathbb{Z}/p^n\mathbb{Z}$
of `NicoteraGroup p n hp2 hn`, defined as the kernel of `SemidirectProduct.rightHom`. -/
def baseSubgroup (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    Subgroup (NicoteraGroup p n hp2 hn) :=
  SemidirectProduct.rightHom.ker

/-- Unfolding equation for `NicoteraGroup.baseSubgroup`. -/
theorem baseSubgroup_def (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    baseSubgroup p n hp2 hn = SemidirectProduct.rightHom.ker := by rfl

/-- Membership criterion for `NicoteraGroup.baseSubgroup`. -/
@[simp, grind =]
theorem mem_baseSubgroup_iff {p n : ℕ} [Fact p.Prime] {hp2 : p ≠ 2} {hn : 2 ≤ n}
    (g : NicoteraGroup p n hp2 hn) :
    g ∈ baseSubgroup p n hp2 hn ↔ g.right = 1 := by rfl

/-- `NicoteraGroup.baseSubgroup` equals the range of `SemidirectProduct.inl`. -/
theorem baseSubgroup_eq_range_inl (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    baseSubgroup p n hp2 hn = SemidirectProduct.inl.range :=
  SemidirectProduct.range_inl_eq_ker_rightHom.symm

/-- `NicoteraGroup.baseSubgroup` is normal in `NicoteraGroup p n hp2 hn`. -/
instance baseSubgroup_normal (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    (baseSubgroup p n hp2 hn).Normal := by
  rw [baseSubgroup_def]; infer_instance

/-- Explicit isomorphism identifying `baseSubgroup p n hp2 hn` with
`Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))`. -/
def baseSubgroupMulEquiv (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    baseSubgroup p n hp2 hn ≃* Multiplicative (ZMod (p ^ n) × ZMod (p ^ n)) where
  toFun g := g.1.left
  invFun c := ⟨SemidirectProduct.inl c, rfl⟩
  left_inv g := Subtype.ext (SemidirectProduct.ext rfl g.2.symm)
  right_inv _ := rfl
  map_mul' g h := by
    have hg : g.1.right = 1 := g.2
    change (g.1 * h.1).left = g.1.left * h.1.left
    rw [SemidirectProduct.mul_left, hg, map_one, MulAut.one_apply]

/-- Forward evaluation of `NicoteraGroup.baseSubgroupMulEquiv`. -/
@[simp, grind =]
theorem baseSubgroupMulEquiv_apply {p n : ℕ} [Fact p.Prime] {hp2 : p ≠ 2} {hn : 2 ≤ n}
    (g : baseSubgroup p n hp2 hn) :
    baseSubgroupMulEquiv p n hp2 hn g = g.1.left := by rfl

/-- Inverse evaluation of `NicoteraGroup.baseSubgroupMulEquiv`. -/
@[simp, grind =]
theorem baseSubgroupMulEquiv_symm_apply {p n : ℕ} [Fact p.Prime] {hp2 : p ≠ 2} {hn : 2 ≤ n}
    (c : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) :
    ((baseSubgroupMulEquiv p n hp2 hn).symm c : NicoteraGroup p n hp2 hn) =
      SemidirectProduct.inl c := by rfl

/-- `NicoteraGroup.baseSubgroup` is commutative. -/
instance isMulCommutative_baseSubgroup (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    IsMulCommutative (baseSubgroup p n hp2 hn) :=
  ⟨⟨fun g h ↦ (baseSubgroupMulEquiv p n hp2 hn).injective (by rw [map_mul, map_mul, mul_comm])⟩⟩

/-- Every element of the base subgroup is preserved by right conjugation by `x` as raising to
the $(1 + p)$-th power: $x^{-1} \mathrm{inl}(c) x = \mathrm{inl}(c^{1 + p})$. -/
theorem conj_inl_x (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    (c : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) :
    (x p n hp2 hn)⁻¹ * SemidirectProduct.inl c * x p n hp2 hn =
      SemidirectProduct.inl (c ^ (1 + p)) := by
  rw [x_def, ← SemidirectProduct.inr.map_inv, ← SemidirectProduct.inl_aut_inv,
    inv_nicoteraAction_ofAdd_one]

/-- Integer power formula for `x`: $x^\alpha = \mathrm{inr}(\mathrm{ofAdd}(\alpha))$. -/
theorem x_zpow_eq_inr (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) (α : ℤ) :
    (x p n hp2 hn) ^ α =
      SemidirectProduct.inr (Multiplicative.ofAdd (α : ZMod (p ^ (n - 1)))) := by
  rw [x_def, ← map_zpow]; congr 1; apply Multiplicative.toAdd.injective; simp [zsmul_eq_mul]

/-- Right conjugation of `SemidirectProduct.inl c` by $x^\alpha$ for any $\alpha \in \mathbb{Z}$
scales $c$ by the unit power $(1 + p)^\alpha \in (\mathbb{Z}/p^n\mathbb{Z})^\times$. -/
theorem conj_inl_x_zpow (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    (c : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) (α : ℤ) :
    ((x p n hp2 hn) ^ α)⁻¹ * SemidirectProduct.inl c * (x p n hp2 hn) ^ α =
      SemidirectProduct.inl
        (c ^ (ZMod.cast (((nicoteraScaleUnit p n) ^ α : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) : ℤ)) := by
  rw [x_zpow_eq_inr, ← SemidirectProduct.inr.map_inv, ← SemidirectProduct.inl_aut_inv, ← map_inv]
  congr 1
  have hinv : (Multiplicative.ofAdd (α : ZMod (p ^ (n - 1))))⁻¹ =
      Multiplicative.ofAdd ((-α : ℤ) : ZMod (p ^ (n - 1))) := by
    apply Multiplicative.toAdd.injective; simp
  rw [hinv, ← ofAdd_toAdd c, nicoteraAction_ofAdd_intCast, neg_neg, ofAdd_toAdd,
    zpow_prod_eq_zcast, ZMod.intCast_zmod_cast]

/-- Right conjugation of `SemidirectProduct.inl c` by $x^k$ for $k \in \mathbb{N}$ gives
$\mathrm{inl}(c^{(1 + p)^k})$. -/
theorem conj_inl_x_pow (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    (c : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) (k : ℕ) :
    ((x p n hp2 hn) ^ k)⁻¹ * SemidirectProduct.inl c * (x p n hp2 hn) ^ k =
      SemidirectProduct.inl (c ^ ((1 + p) ^ k)) := by
  rw [← zpow_natCast, conj_inl_x_zpow]
  congr 1
  rw [zpow_natCast, Units.val_pow_eq_pow_val, coe_nicoteraScaleUnit, zpow_prod_eq_zcast,
    ZMod.intCast_zmod_cast, mul_prod_eq_pow_add_one]
  push_cast; rfl

/-- Commutation relation $\mathrm{inl}(c) \cdot x = x \cdot \mathrm{inl}(c^{1 + p})$. -/
theorem inl_mul_x (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    (c : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) :
    SemidirectProduct.inl c * x p n hp2 hn =
      x p n hp2 hn * SemidirectProduct.inl (c ^ (1 + p)) := by
  rw [← conj_inl_x p n hp2 hn c]; group

private lemma orderOf_ofAdd_prod_left {m : ℕ} (hm : m ≠ 0) :
    orderOf (Multiplicative.ofAdd ((1 : ZMod m), (0 : ZMod m))) = m := by
  have : NeZero m := ⟨hm⟩
  rw [orderOf_eq_iff (Nat.pos_of_ne_zero hm)]
  refine ⟨by apply Multiplicative.toAdd.injective; ext <;> simp, fun k hk1 hk0 hpow ↦ ?_⟩
  have h1 := congrArg (fun z ↦ (Multiplicative.toAdd z).1) hpow
  simp only [toAdd_pow, toAdd_ofAdd, toAdd_one, Prod.fst_zero] at h1
  change k • (1 : ZMod m) = 0 at h1
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h1
  exact absurd (Nat.le_of_dvd hk0 h1) (not_le.mpr hk1)

private lemma orderOf_ofAdd_prod_right {m : ℕ} (hm : m ≠ 0) :
    orderOf (Multiplicative.ofAdd ((0 : ZMod m), (1 : ZMod m))) = m := by
  have : NeZero m := ⟨hm⟩
  rw [orderOf_eq_iff (Nat.pos_of_ne_zero hm)]
  refine ⟨by apply Multiplicative.toAdd.injective; ext <;> simp, fun k hk1 hk0 hpow ↦ ?_⟩
  have h1 := congrArg (fun z ↦ (Multiplicative.toAdd z).2) hpow
  simp only [toAdd_pow, toAdd_ofAdd, toAdd_one, Prod.snd_zero] at h1
  change k • (1 : ZMod m) = 0 at h1
  rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h1
  exact absurd (Nat.le_of_dvd hk0 h1) (not_le.mpr hk1)

/-- The canonical base generator `NicoteraGroup.a` has order $p^n$. -/
theorem orderOf_a (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    orderOf (a p n hp2 hn) = p ^ n := by
  rw [a_def, orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
  exact orderOf_ofAdd_prod_left (pow_ne_zero n (Fact.out : p.Prime).ne_zero)

/-- The canonical base generator `NicoteraGroup.b` has order $p^n$. -/
theorem orderOf_b (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    orderOf (b p n hp2 hn) = p ^ n := by
  rw [b_def, orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective]
  exact orderOf_ofAdd_prod_right (pow_ne_zero n (Fact.out : p.Prime).ne_zero)

/-- The canonical acting generator `NicoteraGroup.x` has order $p^{n - 1}$. -/
theorem orderOf_x (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    orderOf (x p n hp2 hn) = p ^ (n - 1) := by
  have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero (n - 1) (Fact.out : p.Prime).ne_zero⟩
  rw [x_def, orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
  exact ZMod.addOrderOf_one (p ^ (n - 1))

/-- The cyclic subgroups generated by $a$ and $b$ intersect trivially:
$\langle a \rangle \cap \langle b \rangle = \{1\}$. -/
theorem zpowers_a_inf_zpowers_b (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    Subgroup.zpowers (a p n hp2 hn) ⊓ Subgroup.zpowers (b p n hp2 hn) = ⊥ := by
  rw [eq_bot_iff]
  rintro g ⟨hga, hgb⟩
  obtain ⟨ka, rfl⟩ := Subgroup.mem_zpowers_iff.mp hga
  obtain ⟨kb, hkb⟩ := Subgroup.mem_zpowers_iff.mp hgb
  rw [a_def, b_def, ← SemidirectProduct.inl.map_zpow, ← SemidirectProduct.inl.map_zpow,
    SemidirectProduct.inl_inj] at hkb
  have h1 := congrArg (fun z ↦ (Multiplicative.toAdd z).1) hkb
  simp only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul] at h1
  change (kb : ZMod (p ^ n)) * 0 = (ka : ZMod (p ^ n)) * 1 at h1
  simp only [mul_zero, mul_one] at h1
  rw [Subgroup.mem_bot, a_def, ← SemidirectProduct.inl.map_zpow, ← SemidirectProduct.inl.map_one,
    SemidirectProduct.inl_inj]
  apply Multiplicative.toAdd.injective; ext <;> simp [zsmul_eq_mul, ← h1]

/-- The abelian base subgroup `baseSubgroup` is generated by $a$ and $b$. -/
theorem zpowers_a_sup_zpowers_b (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    Subgroup.zpowers (a p n hp2 hn) ⊔ Subgroup.zpowers (b p n hp2 hn) =
      baseSubgroup p n hp2 hn := by
  refine le_antisymm (sup_le (Subgroup.zpowers_le.mpr rfl) (Subgroup.zpowers_le.mpr rfl)) ?_
  intro g hg
  have hg_eq : g = SemidirectProduct.inl g.left :=
    SemidirectProduct.ext rfl ((mem_baseSubgroup_iff g).mp hg)
  rw [hg_eq]
  have hprod :
      SemidirectProduct.inl (φ := nicoteraAction p n hp2 hn) g.left =
        a p n hp2 hn ^ (ZMod.cast (Multiplicative.toAdd g.left).1 : ℤ) *
          b p n hp2 hn ^ (ZMod.cast (Multiplicative.toAdd g.left).2 : ℤ) := by
    simp only [a_def, b_def, ← map_zpow, ← map_mul]
    congr 1; apply Multiplicative.toAdd.injective; ext <;> simp [zsmul_eq_mul]
  rw [hprod]
  exact mul_mem (Subgroup.mem_sup_left (Subgroup.mem_zpowers_iff.mpr ⟨_, rfl⟩))
    (Subgroup.mem_sup_right (Subgroup.mem_zpowers_iff.mpr ⟨_, rfl⟩))

/-- Every cyclic subgroup $\langle \mathrm{inl}(c) \rangle$ of the base subgroup is normal in
$G(n, p)$. -/
theorem zpowers_normal_of_mem_baseSubgroup (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    (c : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) :
    (Subgroup.zpowers (SemidirectProduct.inl c : NicoteraGroup p n hp2 hn)).Normal := by
  refine ⟨fun z hz g ↦ ?_⟩
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hz
  have hconj : g * SemidirectProduct.inl c * g⁻¹ ∈
      Subgroup.zpowers (SemidirectProduct.inl c : NicoteraGroup p n hp2 hn) := by
    set u : ℤ := ZMod.cast (((nicoteraScaleUnit p n ^
      (-(ZMod.cast (Multiplicative.toAdd g.right) : ℤ)) : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)))
    have heq : g * SemidirectProduct.inl c * g⁻¹ = (SemidirectProduct.inl c) ^ u := by
      rw [← SemidirectProduct.inl_left_mul_inr_right g]
      have hact :
          SemidirectProduct.inr (φ := nicoteraAction p n hp2 hn) g.right *
              SemidirectProduct.inl c *
              (SemidirectProduct.inr (φ := nicoteraAction p n hp2 hn) g.right)⁻¹ =
            SemidirectProduct.inl (c ^ u) := by
        rw [← SemidirectProduct.inr.map_inv, ← SemidirectProduct.inl_aut, nicoteraAction_apply,
          zpow_prod_eq_zcast, ZMod.intCast_zmod_cast]
      have hcomm :
          SemidirectProduct.inl (φ := nicoteraAction p n hp2 hn) g.left *
              SemidirectProduct.inl (c ^ u) *
              (SemidirectProduct.inl (φ := nicoteraAction p n hp2 hn) g.left)⁻¹ =
            SemidirectProduct.inl (c ^ u) := by
        rw [← map_inv, ← map_mul, ← map_mul]
        congr 1; apply Multiplicative.toAdd.injective; ext <;> simp
      calc (SemidirectProduct.inl g.left * SemidirectProduct.inr g.right) *
            SemidirectProduct.inl c *
            (SemidirectProduct.inl g.left * SemidirectProduct.inr g.right)⁻¹
          = SemidirectProduct.inl g.left * (SemidirectProduct.inr g.right *
              SemidirectProduct.inl c * (SemidirectProduct.inr g.right)⁻¹) *
              (SemidirectProduct.inl g.left)⁻¹ := by group
        _ = SemidirectProduct.inl (c ^ u) := by rw [hact, hcomm]
        _ = (SemidirectProduct.inl c) ^ u := by rw [map_zpow]
    rw [heq]; exact Subgroup.mem_zpowers_iff.mpr ⟨u, rfl⟩
  rw [← conj_zpow]; exact zpow_mem hconj k

/-- Every element of `baseSubgroup p n hp2 hn` generates a normal cyclic subgroup of $G(n, p)$. -/
theorem zpowers_normal_of_mem_baseSubgroup' (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    {g : NicoteraGroup p n hp2 hn} (hg : g ∈ baseSubgroup p n hp2 hn) :
    (Subgroup.zpowers g).Normal := by
  have hg_eq : g = SemidirectProduct.inl g.left :=
    SemidirectProduct.ext rfl ((mem_baseSubgroup_iff g).mp hg)
  rw [hg_eq]
  exact zpowers_normal_of_mem_baseSubgroup p n hp2 hn g.left

end Basic

/-! ### 3. Order, $p$-Group Property, Lower Central Series, and Nilpotency Class $n$ -/

section Structure

/-- Cardinality of `NicoteraGroup p n hp2 hn`: $|G(n, p)| = p^{3n - 1}$. -/
theorem nat_card (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    Nat.card (NicoteraGroup p n hp2 hn) = p ^ (3 * n - 1) := by
  rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd,
    Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod,
    ← pow_add, ← pow_add]
  congr 1; omega

/-- `NicoteraGroup p n hp2 hn` is finite. -/
instance finite (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    Finite (NicoteraGroup p n hp2 hn) :=
  Nat.finite_of_card_ne_zero
    (by rw [nat_card]; exact pow_ne_zero _ (Fact.out : p.Prime).ne_zero)

/-- `NicoteraGroup p n hp2 hn` is a finite $p$-group. -/
theorem isPGroup (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    IsPGroup p (NicoteraGroup p n hp2 hn) :=
  IsPGroup.of_card (nat_card p n hp2 hn)

/-- The $p^k$-power subgroup $\{(p^k u, p^k v) \mid u, v \in \mathbb{Z}/p^n\mathbb{Z}\}$ of
$\mathbb{Z}/p^n\mathbb{Z} \times \mathbb{Z}/p^n\mathbb{Z}$, whose image under `inl` gives the
$k$-th term $\gamma_k(G(n, p))$ of the lower central series for $k \ge 1$. -/
def basePowSubgroup (p n k : ℕ) : Subgroup (Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) where
  carrier := {c | ∃ u v : ZMod (p ^ n),
    c = Multiplicative.ofAdd ((p : ZMod (p ^ n)) ^ k * u, (p : ZMod (p ^ n)) ^ k * v)}
  one_mem' := ⟨0, 0, by apply Multiplicative.toAdd.injective; ext <;> simp⟩
  mul_mem' := by
    rintro _ _ ⟨u₁, v₁, rfl⟩ ⟨u₂, v₂, rfl⟩
    refine ⟨u₁ + u₂, v₁ + v₂, ?_⟩
    apply Multiplicative.toAdd.injective; ext <;> simp [mul_add]
  inv_mem' := by
    rintro _ ⟨u, v, rfl⟩
    refine ⟨-u, -v, ?_⟩
    apply Multiplicative.toAdd.injective; ext <;> simp

/-- Membership characterization for `NicoteraGroup.basePowSubgroup`. -/
@[simp, grind =]
theorem mem_basePowSubgroup_iff (p n k : ℕ) (c : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) :
    c ∈ basePowSubgroup p n k ↔
      ∃ u v : ZMod (p ^ n),
        c = Multiplicative.ofAdd ((p : ZMod (p ^ n)) ^ k * u, (p : ZMod (p ^ n)) ^ k * v) := by
  rfl

/-- Image of `basePowSubgroup p n 1` under `SemidirectProduct.inl` equals
$\langle a^p \rangle \sqcup \langle b^p \rangle$. -/
theorem map_inl_basePowSubgroup_one (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    Subgroup.map SemidirectProduct.inl (basePowSubgroup p n 1) =
      Subgroup.zpowers (a p n hp2 hn ^ p) ⊔ Subgroup.zpowers (b p n hp2 hn ^ p) := by
  refine le_antisymm ?_ (sup_le (Subgroup.zpowers_le.mpr ?_) (Subgroup.zpowers_le.mpr ?_))
  · rintro _ ⟨c, hc, rfl⟩
    change c ∈ basePowSubgroup p n 1 at hc
    rw [mem_basePowSubgroup_iff] at hc
    obtain ⟨u, v, rfl⟩ := hc
    have hprod :
        SemidirectProduct.inl (φ := nicoteraAction p n hp2 hn)
            (Multiplicative.ofAdd ((p : ZMod (p ^ n)) ^ 1 * u, (p : ZMod (p ^ n)) ^ 1 * v)) =
          (a p n hp2 hn ^ p) ^ (ZMod.cast u : ℤ) * (b p n hp2 hn ^ p) ^ (ZMod.cast v : ℤ) := by
      simp only [a_def, b_def, ← map_pow, ← map_zpow, ← map_mul]
      congr 1; apply Multiplicative.toAdd.injective
      ext <;> simp [zsmul_eq_mul, nsmul_eq_mul, mul_comm]
    rw [hprod]
    exact mul_mem (Subgroup.mem_sup_left (Subgroup.mem_zpowers_iff.mpr ⟨_, rfl⟩))
      (Subgroup.mem_sup_right (Subgroup.mem_zpowers_iff.mpr ⟨_, rfl⟩))
  · refine ⟨Multiplicative.ofAdd ((p : ZMod (p ^ n)) ^ 1 * 1, (p : ZMod (p ^ n)) ^ 1 * 0),
      (mem_basePowSubgroup_iff _ _ _ _).mpr ⟨1, 0, rfl⟩, ?_⟩
    rw [a_def, ← map_pow]; congr 1; apply Multiplicative.toAdd.injective
    ext <;> simp [nsmul_eq_mul]
  · refine ⟨Multiplicative.ofAdd ((p : ZMod (p ^ n)) ^ 1 * 0, (p : ZMod (p ^ n)) ^ 1 * 1),
      (mem_basePowSubgroup_iff _ _ _ _).mpr ⟨0, 1, rfl⟩, ?_⟩
    rw [b_def, ← map_pow]; congr 1; apply Multiplicative.toAdd.injective
    ext <;> simp [nsmul_eq_mul]

private lemma unit_zpow_sub_one_mul_prime {p n : ℕ} (z : ℤ) :
    ∃ q : ZMod (p ^ n),
      (((nicoteraScaleUnit p n ^ z : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) - 1 =
        (p : ZMod (p ^ n)) * q := by
  have hsub : ((nicoteraScaleUnit p n : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) - 1 =
      (p : ZMod (p ^ n)) := by rw [coe_nicoteraScaleUnit, add_sub_cancel_left]
  cases z with
  | ofNat k =>
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow ((nicoteraScaleUnit p n : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))
      1 k
    rw [one_pow, hsub] at hq
    exact ⟨q, by simpa [Units.val_pow_eq_pow_val] using hq⟩
  | negSucc k =>
    obtain ⟨q, hq⟩ := sub_dvd_pow_sub_pow
      (((nicoteraScaleUnit p n)⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) 1 (k + 1)
    rw [one_pow] at hq
    have hinv : ((nicoteraScaleUnit p n : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) *
        (((nicoteraScaleUnit p n)⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) = 1 := Units.mul_inv _
    refine ⟨-((((nicoteraScaleUnit p n)⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * q), ?_⟩
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    linear_combination hq + q * hinv -
      (((nicoteraScaleUnit p n)⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) * q * hsub

private lemma commutatorElement_coords {p n : ℕ} [Fact p.Prime] {hp2 : p ≠ 2} {hn : 2 ≤ n}
    (g₁ g₂ : NicoteraGroup p n hp2 hn) :
    ⁅g₁, g₂⁆.right = 1 ∧
      (Multiplicative.toAdd ⁅g₁, g₂⁆.left).1 =
        (((nicoteraScaleUnit p n ^ (-(ZMod.cast (Multiplicative.toAdd g₁.right) : ℤ)) :
              (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) - 1) * (Multiplicative.toAdd g₂.left).1 -
          (((nicoteraScaleUnit p n ^ (-(ZMod.cast (Multiplicative.toAdd g₂.right) : ℤ)) :
                (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) - 1) * (Multiplicative.toAdd g₁.left).1 ∧
      (Multiplicative.toAdd ⁅g₁, g₂⁆.left).2 =
        (((nicoteraScaleUnit p n ^ (-(ZMod.cast (Multiplicative.toAdd g₁.right) : ℤ)) :
              (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) - 1) * (Multiplicative.toAdd g₂.left).2 -
          (((nicoteraScaleUnit p n ^ (-(ZMod.cast (Multiplicative.toAdd g₂.right) : ℤ)) :
                (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) - 1) * (Multiplicative.toAdd g₁.left).2 := by
  have hxy : ⁅g₁, g₂⁆ = (g₁ * g₂) * (g₂ * g₁)⁻¹ := by group
  have hright : ⁅g₁, g₂⁆.right = 1 := by
    rw [hxy, SemidirectProduct.mul_right, SemidirectProduct.inv_right,
      SemidirectProduct.mul_right, SemidirectProduct.mul_right, mul_comm g₂.right g₁.right,
      mul_inv_cancel]
  have hmul : ⁅g₁, g₂⁆ * (g₂ * g₁) = g₁ * g₂ := by rw [hxy, inv_mul_cancel_right]
  refine ⟨hright, ?_, ?_⟩
  · have hl := congrArg (fun z ↦ (Multiplicative.toAdd z.left).1) hmul
    simp only [SemidirectProduct.mul_left, toAdd_mul, nicoteraAction_apply, hright, toAdd_one,
      ZMod.cast_zero, neg_zero, zpow_zero, Units.val_one, one_mul, Prod.fst_add,
      toAdd_ofAdd] at hl
    linear_combination hl
  · have hl := congrArg (fun z ↦ (Multiplicative.toAdd z.left).2) hmul
    simp only [SemidirectProduct.mul_left, toAdd_mul, nicoteraAction_apply, hright, toAdd_one,
      ZMod.cast_zero, neg_zero, zpow_zero, Units.val_one, one_mul, Prod.snd_add,
      toAdd_ofAdd] at hl
    linear_combination hl

private lemma commutatorElement_inv_x_inl (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    (u v : ZMod (p ^ n)) :
    ⁅(x p n hp2 hn)⁻¹,
        SemidirectProduct.inl (φ := nicoteraAction p n hp2 hn) (Multiplicative.ofAdd (u, v))⁆ =
      SemidirectProduct.inl (Multiplicative.ofAdd ((p : ZMod (p ^ n)) * u,
        (p : ZMod (p ^ n)) * v)) := by
  rw [commutatorElement_def, inv_inv, conj_inl_x, ← map_inv, ← map_mul]
  congr 1; apply Multiplicative.toAdd.injective
  rw [toAdd_mul, toAdd_inv, mul_prod_eq_pow_add_one, toAdd_ofAdd, toAdd_ofAdd]
  ext <;> simp [Nat.cast_add, Nat.cast_one] <;> ring

/-- Derived subgroup of `NicoteraGroup p n hp2 hn`:
$[G(n, p), G(n, p)] = \mathrm{inl}(\mathrm{basePowSubgroup}(p, n, 1)) = \langle a^p \rangle \times
\langle b^p \rangle$. -/
theorem commutator_eq (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    commutator (NicoteraGroup p n hp2 hn) =
      Subgroup.map SemidirectProduct.inl (basePowSubgroup p n 1) := by
  refine le_antisymm (Subgroup.commutator_le.mpr fun g₁ _ g₂ _ ↦ ?_) ?_
  · obtain ⟨hright, hl1, hl2⟩ := commutatorElement_coords g₁ g₂
    obtain ⟨q₁, hq₁⟩ := unit_zpow_sub_one_mul_prime (p := p) (n := n)
      (-(ZMod.cast (Multiplicative.toAdd g₁.right) : ℤ))
    obtain ⟨q₂, hq₂⟩ := unit_zpow_sub_one_mul_prime (p := p) (n := n)
      (-(ZMod.cast (Multiplicative.toAdd g₂.right) : ℤ))
    refine ⟨⁅g₁, g₂⁆.left, (mem_basePowSubgroup_iff _ _ _ _).mpr ⟨
      q₁ * (Multiplicative.toAdd g₂.left).1 - q₂ * (Multiplicative.toAdd g₁.left).1,
      q₁ * (Multiplicative.toAdd g₂.left).2 - q₂ * (Multiplicative.toAdd g₁.left).2, ?_⟩,
      SemidirectProduct.ext rfl hright.symm⟩
    apply Multiplicative.toAdd.injective; rw [toAdd_ofAdd]
    ext
    · rw [hl1, hq₁, hq₂]; simp [pow_one]; ring
    · rw [hl2, hq₁, hq₂]; simp [pow_one]; ring
  · rintro _ ⟨c, hc, rfl⟩
    change c ∈ basePowSubgroup p n 1 at hc
    rw [mem_basePowSubgroup_iff] at hc
    obtain ⟨u, v, rfl⟩ := hc
    simpa [pow_one] using commutatorElement_inv_x_inl p n hp2 hn u v ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)

/-- For every $g_1, g_2 \in G(n, p)$, the cyclic subgroup $\langle [g_1, g_2] \rangle$ is normal
in $G(n, p)$ (`main.tex:141–142`). -/
theorem zpowers_commutatorElement_normal (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    (g₁ g₂ : NicoteraGroup p n hp2 hn) :
    (Subgroup.zpowers ⁅g₁, g₂⁆).Normal := by
  refine zpowers_normal_of_mem_baseSubgroup' p n hp2 hn ?_
  rw [mem_baseSubgroup_iff]
  exact (commutatorElement_coords g₁ g₂).1

private lemma commutator_map_inl_basePowSubgroup (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hn : 2 ≤ n) (k : ℕ) :
    ⁅Subgroup.map (SemidirectProduct.inl (φ := nicoteraAction p n hp2 hn))
          (basePowSubgroup p n k),
        (⊤ : Subgroup (NicoteraGroup p n hp2 hn))⁆ =
      Subgroup.map (SemidirectProduct.inl (φ := nicoteraAction p n hp2 hn))
        (basePowSubgroup p n (k + 1)) := by
  refine le_antisymm (Subgroup.commutator_le.mpr fun g₁ hg₁ g₂ _ ↦ ?_) ?_
  · obtain ⟨c₁, hc₁, rfl⟩ := hg₁
    change c₁ ∈ basePowSubgroup p n k at hc₁
    rw [mem_basePowSubgroup_iff] at hc₁
    obtain ⟨u₁, v₁, rfl⟩ := hc₁
    set g₁' : NicoteraGroup p n hp2 hn :=
      SemidirectProduct.inl (Multiplicative.ofAdd ((p : ZMod (p ^ n)) ^ k * u₁,
        (p : ZMod (p ^ n)) ^ k * v₁))
    obtain ⟨hright, hl1, hl2⟩ := commutatorElement_coords g₁' g₂
    obtain ⟨q₂, hq₂⟩ := unit_zpow_sub_one_mul_prime (p := p) (n := n)
      (-(ZMod.cast (Multiplicative.toAdd g₂.right) : ℤ))
    refine ⟨⁅g₁', g₂⁆.left, (mem_basePowSubgroup_iff _ _ _ _).mpr ⟨-(q₂ * u₁), -(q₂ * v₁), ?_⟩,
      SemidirectProduct.ext rfl hright.symm⟩
    apply Multiplicative.toAdd.injective; rw [toAdd_ofAdd]
    ext
    · rw [hl1, hq₂]
      simp only [g₁', SemidirectProduct.right_inl, toAdd_one, ZMod.cast_zero, neg_zero, zpow_zero,
        Units.val_one, sub_self, zero_mul, SemidirectProduct.left_inl, toAdd_ofAdd, zero_sub,
        pow_succ']
      ring
    · rw [hl2, hq₂]
      simp only [g₁', SemidirectProduct.right_inl, toAdd_one, ZMod.cast_zero, neg_zero, zpow_zero,
        Units.val_one, sub_self, zero_mul, SemidirectProduct.left_inl, toAdd_ofAdd, zero_sub,
        pow_succ']
      ring
  · rintro _ ⟨c, hc, rfl⟩
    change c ∈ basePowSubgroup p n (k + 1) at hc
    rw [mem_basePowSubgroup_iff] at hc
    obtain ⟨u, v, rfl⟩ := hc
    have hcomm := commutatorElement_inv_x_inl p n hp2 hn ((p : ZMod (p ^ n)) ^ k * u)
      ((p : ZMod (p ^ n)) ^ k * v)
    have hmem :
        SemidirectProduct.inl (φ := nicoteraAction p n hp2 hn)
            (Multiplicative.ofAdd ((p : ZMod (p ^ n)) ^ k * u, (p : ZMod (p ^ n)) ^ k * v)) ∈
          Subgroup.map SemidirectProduct.inl (basePowSubgroup p n k) :=
      ⟨_, (mem_basePowSubgroup_iff _ _ _ _).mpr ⟨u, v, rfl⟩, rfl⟩
    have heq :
        ⁅SemidirectProduct.inl (φ := nicoteraAction p n hp2 hn)
            (Multiplicative.ofAdd ((p : ZMod (p ^ n)) ^ k * u, (p : ZMod (p ^ n)) ^ k * v)),
          (x p n hp2 hn)⁻¹⁆ =
          (SemidirectProduct.inl (φ := nicoteraAction p n hp2 hn)
            (Multiplicative.ofAdd ((p : ZMod (p ^ n)) ^ (k + 1) * u,
              (p : ZMod (p ^ n)) ^ (k + 1) * v)))⁻¹ := by
      rw [← commutatorElement_inv, hcomm, inv_inj, SemidirectProduct.inl_inj]
      apply Multiplicative.toAdd.injective; ext <;> simp [pow_succ', mul_assoc]
    have hmem_inv :
        (SemidirectProduct.inl (φ := nicoteraAction p n hp2 hn)
          (Multiplicative.ofAdd ((p : ZMod (p ^ n)) ^ (k + 1) * u,
            (p : ZMod (p ^ n)) ^ (k + 1) * v)))⁻¹ ∈
          ⁅Subgroup.map (SemidirectProduct.inl (φ := nicoteraAction p n hp2 hn))
              (basePowSubgroup p n k),
            (⊤ : Subgroup (NicoteraGroup p n hp2 hn))⁆ := by
      rw [← heq]; exact Subgroup.commutator_mem_commutator hmem (Subgroup.mem_top _)
    simpa only [inv_inv] using inv_mem hmem_inv

/-- For every $k \ge 1$, the $k$-th term of the lower central series of `NicoteraGroup p n hp2 hn`
equals `Subgroup.map SemidirectProduct.inl (basePowSubgroup p n k)`. -/
theorem lowerCentralSeries_top_eq (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    {k : ℕ} (hk : 1 ≤ k) :
    Subgroup.lowerCentralSeries (⊤ : Subgroup (NicoteraGroup p n hp2 hn)) k =
      Subgroup.map SemidirectProduct.inl (basePowSubgroup p n k) := by
  induction k, hk using Nat.le_induction with
  | base => rw [Subgroup.top_lowerCentralSeries_one, commutator_eq]
  | succ k _ ih => rw [Subgroup.lowerCentralSeries_succ, ih, commutator_map_inl_basePowSubgroup]

private lemma basePowSubgroup_eq_bot_of_le (p n k : ℕ) (hle : n ≤ k) :
    basePowSubgroup p n k = ⊥ := by
  rw [eq_bot_iff]
  rintro c hc
  rw [mem_basePowSubgroup_iff] at hc
  obtain ⟨u, v, rfl⟩ := hc
  rw [Subgroup.mem_bot]
  apply Multiplicative.toAdd.injective; ext <;> simp [zmod_prime_pow_eq_zero_of_le hle]

/-- `NicoteraGroup p n hp2 hn` is nilpotent. -/
instance isNilpotent (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    Group.IsNilpotent (NicoteraGroup p n hp2 hn) := by
  refine Subgroup.nilpotent_iff_lowerCentralSeries.mpr ⟨n, ?_⟩
  rw [lowerCentralSeries_top_eq p n hp2 hn (by omega), basePowSubgroup_eq_bot_of_le p n n le_rfl,
    Subgroup.map_bot]

/-- `NicoteraGroup p n hp2 hn` has exact nilpotency class $n$. -/
theorem nilpotencyClass_eq (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    Group.nilpotencyClass (NicoteraGroup p n hp2 hn) = n := by
  have hle : Group.nilpotencyClass (NicoteraGroup p n hp2 hn) ≤ n := by
    rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le,
      lowerCentralSeries_top_eq p n hp2 hn (by omega), basePowSubgroup_eq_bot_of_le p n n le_rfl,
      Subgroup.map_bot]
  have hnle : ¬ Group.nilpotencyClass (NicoteraGroup p n hp2 hn) ≤ n - 1 := by
    rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le,
      lowerCentralSeries_top_eq p n hp2 hn (by omega)]
    intro hbot
    have hmem :
        SemidirectProduct.inl (φ := nicoteraAction p n hp2 hn)
            (Multiplicative.ofAdd ((p : ZMod (p ^ n)) ^ (n - 1), 0)) ∈
          Subgroup.map SemidirectProduct.inl (basePowSubgroup p n (n - 1)) :=
      ⟨_, (mem_basePowSubgroup_iff _ _ _ _).mpr ⟨1, 0, by simp⟩, rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    have hl := congrArg (fun z ↦ (Multiplicative.toAdd z.left).1) hmem
    simp only [SemidirectProduct.left_inl, SemidirectProduct.one_left, toAdd_ofAdd, toAdd_one,
      Prod.fst_zero] at hl
    have hdvd : p ^ n ∣ p ^ (n - 1) :=
      (ZMod.natCast_eq_zero_iff (p ^ (n - 1)) (p ^ n)).mp (by push_cast; exact hl)
    have hle' := (Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt).mp hdvd
    omega
  omega

/-- Every element of the derived subgroup `[NicoteraGroup p n hp2 hn, NicoteraGroup p n hp2 hn]`
has order dividing $p^{n - 1}$. -/
theorem pow_prime_pow_sub_one_eq_one_of_mem_commutator (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hn : 2 ≤ n) {g : NicoteraGroup p n hp2 hn}
    (hg : g ∈ commutator (NicoteraGroup p n hp2 hn)) :
    g ^ (p ^ (n - 1)) = 1 := by
  rw [commutator_eq] at hg
  obtain ⟨c, hc, rfl⟩ := hg
  change c ∈ basePowSubgroup p n 1 at hc
  rw [mem_basePowSubgroup_iff] at hc
  obtain ⟨u, v, rfl⟩ := hc
  rw [← SemidirectProduct.inl.map_pow, ← SemidirectProduct.inl.map_one, SemidirectProduct.inl_inj]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_ofAdd, toAdd_one]
  have hpn : (p : ZMod (p ^ n)) ^ (n - 1) * (p : ZMod (p ^ n)) = 0 := by
    rw [← pow_succ, show n - 1 + 1 = n by omega]
    exact zmod_prime_pow_eq_zero_of_le le_rfl
  ext <;> simp [nsmul_eq_mul, ← mul_assoc, hpn]

/-- Explicit quotient isomorphism identifying $G(n, p) / A$ with $\mathbb{Z}/p^{n-1}\mathbb{Z}$,
showing that `NicoteraGroup p n hp2 hn` is abelian-by-cyclic. -/
def quotient_baseSubgroup_mulEquiv (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    NicoteraGroup p n hp2 hn ⧸ baseSubgroup p n hp2 hn ≃*
      Multiplicative (ZMod (p ^ (n - 1))) :=
  QuotientGroup.quotientKerEquivOfRightInverse SemidirectProduct.rightHom
    SemidirectProduct.inr SemidirectProduct.rightHom_inr

/-- Forward evaluation of `NicoteraGroup.quotient_baseSubgroup_mulEquiv` on a coset. -/
@[simp, grind =]
theorem quotient_baseSubgroup_mulEquiv_mk (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    (g : NicoteraGroup p n hp2 hn) :
    quotient_baseSubgroup_mulEquiv p n hp2 hn (QuotientGroup.mk g) = g.right := by rfl

/-- Inverse evaluation of `NicoteraGroup.quotient_baseSubgroup_mulEquiv`. -/
@[simp, grind =]
theorem quotient_baseSubgroup_mulEquiv_symm_apply (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hn : 2 ≤ n) (y : Multiplicative (ZMod (p ^ (n - 1)))) :
    (quotient_baseSubgroup_mulEquiv p n hp2 hn).symm y =
      QuotientGroup.mk (SemidirectProduct.inr y) := by rfl

/-- The quotient `NicoteraGroup p n hp2 hn ⧸ baseSubgroup p n hp2 hn` is cyclic. -/
instance isCyclic_quotient_baseSubgroup (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    IsCyclic (NicoteraGroup p n hp2 hn ⧸ baseSubgroup p n hp2 hn) :=
  isCyclic_of_surjective _ (quotient_baseSubgroup_mulEquiv p n hp2 hn).symm.surjective

private lemma inl_mul_inv_x_pow_pow (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    (c : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) (r m : ℕ) :
    (SemidirectProduct.inl c * (x p n hp2 hn ^ r)⁻¹) ^ m =
      SemidirectProduct.inl (c ^ (∑ i ∈ Finset.range m, (1 + p) ^ (r * i))) *
        ((x p n hp2 hn ^ r)⁻¹) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    set y : NicoteraGroup p n hp2 hn := (x p n hp2 hn ^ r)⁻¹
    have hcomm : y ^ m * SemidirectProduct.inl c =
        SemidirectProduct.inl (c ^ ((1 + p) ^ (r * m))) * y ^ m := by
      have hconj := conj_inl_x_pow p n hp2 hn c (r * m)
      rw [pow_mul] at hconj
      calc y ^ m * SemidirectProduct.inl c
          = ((x p n hp2 hn ^ r) ^ m)⁻¹ * SemidirectProduct.inl c *
              ((x p n hp2 hn ^ r) ^ m) * y ^ m := by simp only [y, inv_pow]; group
        _ = SemidirectProduct.inl (c ^ ((1 + p) ^ (r * m))) * y ^ m := by rw [hconj]
    calc (SemidirectProduct.inl c * y) ^ (m + 1)
        = (SemidirectProduct.inl (c ^ (∑ i ∈ Finset.range m, (1 + p) ^ (r * i))) * y ^ m) *
            (SemidirectProduct.inl c * y) := by rw [pow_succ, ih]
      _ = SemidirectProduct.inl (c ^ (∑ i ∈ Finset.range m, (1 + p) ^ (r * i))) *
            (y ^ m * SemidirectProduct.inl c) * y := by group
      _ = (SemidirectProduct.inl (c ^ (∑ i ∈ Finset.range m, (1 + p) ^ (r * i))) *
            SemidirectProduct.inl (c ^ ((1 + p) ^ (r * m)))) * (y ^ m * y) := by
          rw [hcomm]; group
      _ = SemidirectProduct.inl (c ^ (∑ i ∈ Finset.range (m + 1), (1 + p) ^ (r * i))) *
            y ^ (m + 1) := by
          rw [← map_mul, ← pow_add, ← Finset.sum_range_succ, ← pow_succ]

private lemma inl_pow_eq_of_modEq {p n : ℕ} [Fact p.Prime] {hp2 : p ≠ 2} {hn : 2 ≤ n}
    (c : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) {a b : ℕ} (h : a ≡ b [MOD p ^ n]) :
    (SemidirectProduct.inl (φ := nicoteraAction p n hp2 hn) c) ^ a =
      (SemidirectProduct.inl (φ := nicoteraAction p n hp2 hn) c) ^ b := by
  rw [← map_pow, ← map_pow]; congr 1; apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_pow]
  have hab : (a : ZMod (p ^ n)) = (b : ZMod (p ^ n)) :=
    (ZMod.natCast_eq_natCast_iff a b (p ^ n)).mpr h
  ext <;> simp [nsmul_eq_mul, hab]

/-- Power identity for elements of the form `inl c * x ^ α`:
$(\mathrm{inl}(c) \cdot x^\alpha)^{p^{n - 1}} = \mathrm{inl}(c)^{p^{n - 1}}$ for all
$c \in A$ and $\alpha \in \mathbb{Z}$. -/
theorem inl_mul_x_zpow_pow_prime_pow (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    (c : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) (α : ℤ) :
    (SemidirectProduct.inl c * x p n hp2 hn ^ α) ^ (p ^ (n - 1)) =
      (SemidirectProduct.inl c) ^ (p ^ (n - 1)) := by
  have : NeZero (p ^ (n - 1)) := ⟨pow_ne_zero (n - 1) (Fact.out : p.Prime).ne_zero⟩
  set r : ℕ := (-(α : ZMod (p ^ (n - 1)))).val
  have hx_eq : x p n hp2 hn ^ α = (x p n hp2 hn ^ r)⁻¹ := by
    rw [x_zpow_eq_inr, x_def, ← map_pow, ← map_inv]; congr 1
    apply Multiplicative.toAdd.injective
    simp only [toAdd_ofAdd, toAdd_inv, toAdd_pow, nsmul_eq_mul, mul_one, r,
      ZMod.natCast_zmod_val, neg_neg]
  have hx_pow_one : (x p n hp2 hn ^ α) ^ (p ^ (n - 1)) = 1 := by
    have hx1 := pow_orderOf_eq_one (x p n hp2 hn)
    rw [orderOf_x] at hx1
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hx1, one_zpow]
  rw [hx_eq, inl_mul_inv_x_pow_pow, ← hx_eq, hx_pow_one, mul_one, map_pow]
  exact inl_pow_eq_of_modEq c (sum_pow_one_add_prime_modEq Fact.out hp2 hn r)

private lemma x_mul_inl_pow (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    (c : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) (m : ℕ) :
    (x p n hp2 hn * SemidirectProduct.inl c) ^ m =
      x p n hp2 hn ^ m * (SemidirectProduct.inl c) ^ (∑ i ∈ Finset.range m, (1 + p) ^ i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    set S : ℕ := ∑ i ∈ Finset.range m, (1 + p) ^ i
    have hsum_succ : (1 + p) * S + 1 = ∑ i ∈ Finset.range (m + 1), (1 + p) ^ i := by
      rw [Finset.sum_range_succ', pow_zero, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun i _ ↦ (pow_succ' (1 + p) i).symm
    calc (x p n hp2 hn * SemidirectProduct.inl c) ^ (m + 1)
        = (x p n hp2 hn ^ m * SemidirectProduct.inl (c ^ S)) *
            (x p n hp2 hn * SemidirectProduct.inl c) := by rw [pow_succ, ih, ← map_pow]
      _ = x p n hp2 hn ^ m * (SemidirectProduct.inl (c ^ S) * x p n hp2 hn) *
            SemidirectProduct.inl c := by group
      _ = (x p n hp2 hn ^ m * x p n hp2 hn) *
            (SemidirectProduct.inl (c ^ ((1 + p) * S)) * SemidirectProduct.inl c) := by
          rw [inl_mul_x, ← pow_mul, mul_comm S (1 + p)]; group
      _ = x p n hp2 hn ^ (m + 1) *
            (SemidirectProduct.inl c) ^ (∑ i ∈ Finset.range (m + 1), (1 + p) ^ i) := by
          rw [← pow_succ, ← map_mul, ← pow_succ, hsum_succ, map_pow]

/-- Power identity for elements of the form `x * inl c`: for all $c \in A$ and $k \in \mathbb{N}$,
there exists $l \in \mathbb{N}$ such that
$(x \cdot \mathrm{inl}(c))^{p^k} = x^{p^k} \cdot \mathrm{inl}(c)^{(1 + l p) p^k}$. -/
theorem x_mul_inl_pow_prime_pow (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    (c : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) (k : ℕ) :
    ∃ l : ℕ,
      (x p n hp2 hn * SemidirectProduct.inl c) ^ (p ^ k) =
        x p n hp2 hn ^ (p ^ k) * (SemidirectProduct.inl c) ^ ((1 + l * p) * p ^ k) := by
  obtain ⟨l, hl⟩ := sum_range_pow_one_add_prime_pow_exists Fact.out hp2 k
  exact ⟨l, by rw [x_mul_inl_pow, hl]⟩

/-- If $v \in A$ has order $p^n$ and $x^\alpha$ commutes with $\mathrm{inl}(v)$, then
$p^{n - 1} \mid \alpha$. -/
theorem zpow_x_comm_dvd_of_orderOf (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    {v : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))}
    (hv : orderOf (SemidirectProduct.inl v : NicoteraGroup p n hp2 hn) = p ^ n)
    {α : ℤ}
    (hcomm : x p n hp2 hn ^ α * SemidirectProduct.inl v =
      SemidirectProduct.inl v * x p n hp2 hn ^ α) :
    (p ^ (n - 1) : ℤ) ∣ α := by
  have hv_ord : orderOf v = p ^ n := by
    rwa [← orderOf_injective (SemidirectProduct.inl (φ := nicoteraAction p n hp2 hn))
      SemidirectProduct.inl_injective]
  have hconj :
      ((x p n hp2 hn) ^ α)⁻¹ * SemidirectProduct.inl v * (x p n hp2 hn) ^ α =
        SemidirectProduct.inl v := by rw [mul_assoc, ← hcomm]; group
  rw [conj_inl_x_zpow, SemidirectProduct.inl_inj] at hconj
  have hsub : v ^ ((ZMod.cast
      (((nicoteraScaleUnit p n) ^ α : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) : ℤ) - 1) = 1 := by
    rw [zpow_sub, zpow_one, hconj, mul_inv_cancel]
  have hdvd : (p ^ n : ℤ) ∣ (ZMod.cast
      (((nicoteraScaleUnit p n) ^ α : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) : ℤ) - 1 := by
    have h0 := orderOf_dvd_iff_zpow_eq_one.mpr hsub
    rwa [hv_ord] at h0
  have hzmod :
      (((nicoteraScaleUnit p n) ^ α : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) = 1 := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ n)).mpr hdvd
    push_cast at h0
    exact sub_eq_zero.mp h0
  exact (coe_nicoteraScaleUnit_zpow_eq_one_iff Fact.out hp2 (by omega) α).mp hzmod

/-- If $v \in A$ has order $p^n$ and $x^\alpha$ commutes with $\mathrm{inl}(v)$, then
$x^\alpha = 1$. -/
theorem zpow_x_comm_eq_one_of_orderOf (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    {v : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))}
    (hv : orderOf (SemidirectProduct.inl v : NicoteraGroup p n hp2 hn) = p ^ n)
    {α : ℤ}
    (hcomm : x p n hp2 hn ^ α * SemidirectProduct.inl v =
      SemidirectProduct.inl v * x p n hp2 hn ^ α) :
    x p n hp2 hn ^ α = 1 := by
  have hdvd := zpow_x_comm_dvd_of_orderOf p n hp2 hn hv hcomm
  rw [← orderOf_dvd_iff_zpow_eq_one, orderOf_x]
  exact hdvd

/-- For every element $v \in A$ of order $p^n$, its centralizer in $G(n, p)$ is contained in
`baseSubgroup p n hp2 hn`: $C_G(\mathrm{inl}(v)) \le A$. -/
theorem centralizer_inl_le_baseSubgroup (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    {v : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))}
    (hv : orderOf (SemidirectProduct.inl v : NicoteraGroup p n hp2 hn) = p ^ n) :
    Subgroup.centralizer {(SemidirectProduct.inl v : NicoteraGroup p n hp2 hn)} ≤
      baseSubgroup p n hp2 hn := by
  intro g hg
  have hcomm : g * SemidirectProduct.inl v = SemidirectProduct.inl v * g :=
    (Subgroup.mem_centralizer_iff.mp hg (SemidirectProduct.inl v) rfl).symm
  set c₁ : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n)) := g.left
  set α : ℤ := (ZMod.cast (Multiplicative.toAdd g.right) : ℤ)
  have hgr : SemidirectProduct.inr (φ := nicoteraAction p n hp2 hn) g.right =
      x p n hp2 hn ^ α := by rw [x_zpow_eq_inr, ZMod.intCast_zmod_cast, ofAdd_toAdd]
  have hdecomp : g = SemidirectProduct.inl c₁ * x p n hp2 hn ^ α := by
    rw [← hgr, SemidirectProduct.inl_left_mul_inr_right]
  have hcomm_inl : SemidirectProduct.inl (φ := nicoteraAction p n hp2 hn) c₁ *
      SemidirectProduct.inl v = SemidirectProduct.inl v * SemidirectProduct.inl c₁ := by
    rw [← map_mul, ← map_mul]; congr 1
    apply Multiplicative.toAdd.injective; ext <;> simp [add_comm]
  have hxcomm : x p n hp2 hn ^ α * SemidirectProduct.inl v =
      SemidirectProduct.inl v * x p n hp2 hn ^ α := by
    apply mul_left_cancel (a := SemidirectProduct.inl (φ := nicoteraAction p n hp2 hn) c₁)
    calc SemidirectProduct.inl c₁ * (x p n hp2 hn ^ α * SemidirectProduct.inl v)
        = (SemidirectProduct.inl c₁ * x p n hp2 hn ^ α) * SemidirectProduct.inl v := by
          rw [mul_assoc]
      _ = g * SemidirectProduct.inl v := by rw [← hdecomp]
      _ = SemidirectProduct.inl v * g := hcomm
      _ = (SemidirectProduct.inl v * SemidirectProduct.inl c₁) * x p n hp2 hn ^ α := by
          rw [hdecomp, mul_assoc]
      _ = SemidirectProduct.inl c₁ * (SemidirectProduct.inl v * x p n hp2 hn ^ α) := by
          rw [← hcomm_inl, mul_assoc]
  have hx1 := zpow_x_comm_eq_one_of_orderOf p n hp2 hn hv hxcomm
  rw [← hgr] at hx1
  rw [mem_baseSubgroup_iff]
  simpa using congrArg SemidirectProduct.right hx1

/-- For every element $v \in \mathrm{baseSubgroup}$ of order $p^n$, its centralizer in $G(n, p)$
is contained in `baseSubgroup p n hp2 hn`. -/
theorem centralizer_le_baseSubgroup_of_orderOf (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    {v : NicoteraGroup p n hp2 hn} (hvA : v ∈ baseSubgroup p n hp2 hn)
    (hv : orderOf v = p ^ n) :
    Subgroup.centralizer {v} ≤ baseSubgroup p n hp2 hn := by
  have hv_eq : v = SemidirectProduct.inl v.left :=
    SemidirectProduct.ext rfl ((mem_baseSubgroup_iff v).mp hvA)
  rw [hv_eq] at hv ⊢
  exact centralizer_inl_le_baseSubgroup p n hp2 hn hv

end Structure

end NicoteraGroup

end Papers.arxiv_2405_08433
