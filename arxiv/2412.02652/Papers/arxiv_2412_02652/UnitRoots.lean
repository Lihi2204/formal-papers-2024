module

/- Source paper attribution (adapted work):
   Adapted from: Cristina Flaut and Andreea Baias, "The number of k-potent elements in the
   quaternion algebra HZp", arXiv:2412.02652 (v1), https://arxiv.org/abs/2412.02652.
   Copyright (c) 2024 Cristina Flaut and Andreea Baias. Licensed under Creative Commons
   Attribution 4.0 International (CC BY 4.0: https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode); provided without
   warranties (CC BY 4.0 Section 5 disclaimer of warranties). Modifications: AI-generated
   Lean 4 formalization adapted from the arXiv preprint; no endorsement by the original
   authors or licensors is implied.
-/

public import Papers.arxiv_2412_02652.Defs

import Papers.arxiv_2412_02652.FivePotent
import Papers.arxiv_2412_02652.LowPotent
import Papers.arxiv_2412_02652.Preliminaries

/-!
# Counting roots of `x ^ k = 1` in the quaternion algebra `ℍ[ZMod p]`

This module formalizes Section 6 (*An application: counting solutions of $x^k = 1$ in
$\mathbb{H}_{\mathbb{Z}_p}$*) of Cristina Flaut and Andreea Baias, *"The number of $k$-potent
elements in the quaternion algebra $\mathbb{H}_{\mathbb{Z}_p}$"* (`arXiv:2412.02652v1`), proved
under standard Lean axioms.

For any positive integer $k > 0$, every solution $x \in \mathbb{H}_{\mathbb{Z}_p}$ of $x^k = 1$ is
a unit whose multiplicative order $d$ divides $k$. Partitioning the solution set by exact
multiplicative order $d \mid k$ separates $x = 1$ ($d = 1$, $\mathcal{S}_1 = 1$) from the divisors
$d > 1$, where units of exact order $d$ are in bijection with $(d + 1)$-potent quaternions of
nonzero norm, of cardinality $\mathcal{S}_d = \mathcal{I}_p(d + 1) - \Theta_p(d + 1)\,p(p + 1)$.
This establishes the general divisor-sum formula
$$\mathcal{N}_p(k) = 1 + \sum_{\substack{d \mid k \\ d > 1}}
  \bigl(\mathcal{I}_p(d + 1) - \Theta_p(d + 1)\,p(p + 1)\bigr)$$
alongside all three explicit evaluations $\mathcal{N}_3(4) = 20$, $\mathcal{N}_3(6) = 30$, and
$\mathcal{N}_5(4) = 184$.

## Main declarations

* `Quaternion.unitRootCount`: number $\mathcal{N}_p(k)$ of solutions
  $x \in \mathbb{H}[\mathbb{Z}_p]$ to $x^k = 1$, together with `Quaternion.unitRootCount_def` and
  `Quaternion.unitRootCount_eq_card_filter`.
* `Quaternion.exactOrderQuatCount`: number $\mathcal{S}_d$ of units $u \in
  (\mathbb{H}[\mathbb{Z}_p])^\times$ of exact multiplicative order $d$, together with
  `Quaternion.exactOrderQuatCount_def`, `Quaternion.exactOrderQuatCount_eq_card_filter`,
  `Quaternion.exactOrderQuatCount_one`, and `Quaternion.exactOrderQuatCount_eq_sub`.
* `Quaternion.unitRootCount_eq_sum_divisors`, `Quaternion.unitRootCount_eq_one_add_sum_divisors`,
  `Quaternion.coe_int_unitRootCount_eq`: divisor-order partition and $(d + 1)$-potent divisor-sum
  formula for $\mathcal{N}_p(k)$ in `ℕ` and in `ℤ`.
* `Quaternion.unitRootCount_three_four`,
  `Quaternion.card_isKPotent_seven_and_normSq_ne_zero_three`,
  `Quaternion.unitRootCount_three_six`, `Quaternion.unitRootCount_five_four`: explicit evaluations
  $\mathcal{N}_3(4) = 20$, $|\{x \in \mathbb{H}_{\mathbb{Z}_3} : \mathrm{IsKPotent}\ 7\ x \wedge
  \mathbf{n}_x \neq 0\}| = 8$, $\mathcal{N}_3(6) = 30$, and $\mathcal{N}_5(4) = 184$.

## Source correspondence

* Section 6, notation $\mathcal{N}_p(k)$ and $\mathcal{S}_d$ (`main.tex` lines 928–950):
  `Quaternion.unitRootCount`, `Quaternion.exactOrderQuatCount`,
  `Quaternion.exactOrderQuatCount_one`, `Quaternion.exactOrderQuatCount_eq_sub`.
* Section 6, Theorem 22, equation (14) (`main.tex` lines 946–962):
  `Quaternion.unitRootCount_eq_sum_divisors`, `Quaternion.unitRootCount_eq_one_add_sum_divisors`,
  `Quaternion.coe_int_unitRootCount_eq`.
* Section 6, Example 23(i)–(iii) (`main.tex` lines 964–999):
  `Quaternion.unitRootCount_three_four`,
  `Quaternion.card_isKPotent_seven_and_normSq_ne_zero_three`,
  `Quaternion.unitRootCount_three_six`, `Quaternion.unitRootCount_five_four`.
-/

public section

namespace Papers.arxiv_2412_02652

open scoped _root_.Quaternion Papers.arxiv_2412_02652 Papers.arxiv_2412_02652.QuaternionAlgebra
open _root_.Quaternion _root_.QuaternionAlgebra

namespace Quaternion

/-! ### 1. Unit-root count `unitRootCount` and exact-order unit count `exactOrderQuatCount` -/

section Counts

/-- Number $\mathcal{N}_p(k)$ of quaternions `x : ℍ[ZMod p]` satisfying `x ^ k = 1`. -/
noncomputable def unitRootCount (p k : ℕ) : ℕ :=
  Nat.card {x : ℍ[ZMod p] // x ^ k = 1}

/-- Definitional expansion of `Quaternion.unitRootCount`. -/
theorem unitRootCount_def (p k : ℕ) :
    unitRootCount p k = Nat.card {x : ℍ[ZMod p] // x ^ k = 1} := by
  rfl

/-- For nonzero `p`, `Quaternion.unitRootCount p k` equals the cardinality of the `Finset.univ`
filter of solutions to `x ^ k = 1` in `ℍ[ZMod p]`. -/
theorem unitRootCount_eq_card_filter (p k : ℕ) [NeZero p] :
    unitRootCount p k = (Finset.univ.filter fun x : ℍ[ZMod p] ↦ x ^ k = 1).card := by
  rw [unitRootCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Number $\mathcal{S}_d$ of units `u : (ℍ[ZMod p])ˣ` of exact multiplicative order `d`. -/
noncomputable def exactOrderQuatCount (p d : ℕ) : ℕ :=
  Nat.card {u : (ℍ[ZMod p])ˣ // orderOf u = d}

/-- Definitional expansion of `Quaternion.exactOrderQuatCount`. -/
theorem exactOrderQuatCount_def (p d : ℕ) :
    exactOrderQuatCount p d = Nat.card {u : (ℍ[ZMod p])ˣ // orderOf u = d} := by
  rfl

/-- For nonzero `p`, `Quaternion.exactOrderQuatCount p d` equals the cardinality of the
`Finset.univ` filter of units in `(ℍ[ZMod p])ˣ` of order `d`. -/
theorem exactOrderQuatCount_eq_card_filter (p d : ℕ) [NeZero p] :
    exactOrderQuatCount p d = (Finset.univ.filter fun u : (ℍ[ZMod p])ˣ ↦ orderOf u = d).card := by
  rw [exactOrderQuatCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- The identity `1` is the unique unit in `(ℍ[ZMod p])ˣ` of multiplicative order `1`. -/
theorem exactOrderQuatCount_one (p : ℕ) : exactOrderQuatCount p 1 = 1 := by
  rw [exactOrderQuatCount_def]
  simp_rw [orderOf_eq_one_iff]
  exact Nat.card_unique

private def exactOrderEquivKPotentNeZero {p d : ℕ} [Fact p.Prime] (hd : 2 ≤ d) :
    {u : (ℍ[ZMod p])ˣ // orderOf u = d} ≃
      {x : ℍ[ZMod p] // IsKPotent (d + 1) x ∧ Quaternion.normSq x ≠ 0} where
  toFun u :=
    ⟨(u.1 : ℍ[ZMod p]),
      isKPotent_coe_unit_iff.mpr ⟨by omega, by rw [u.2, Nat.add_sub_cancel]⟩,
      by
        have hnu : IsUnit (QuaternionAlgebra.normForm (-1 : ZMod p) 0 (-1) (u.1 : ℍ[ZMod p])) :=
          (QuaternionAlgebra.isUnit_iff_normForm_isUnit (-1 : ZMod p) 0 (-1)
            (u.1 : ℍ[ZMod p])).mp u.1.isUnit
        rw [Quaternion.normSq_eq_normForm]
        exact hnu.ne_zero⟩
  invFun x :=
    ⟨QuaternionAlgebra.unitOfNormUnit x.1 (Units.mk0 (Quaternion.normSq x.1) x.2.2)
        (by rw [Units.val_mk0, ← Quaternion.normSq_eq_normForm]),
      by
        have hkp :
            IsKPotent (d + 1)
              ((QuaternionAlgebra.unitOfNormUnit x.1 (Units.mk0 (Quaternion.normSq x.1) x.2.2)
                (by rw [Units.val_mk0,
                  ← Quaternion.normSq_eq_normForm]) : (ℍ[ZMod p])ˣ) : ℍ[ZMod p]) := by
          rw [QuaternionAlgebra.val_unitOfNormUnit]
          exact x.2.1
        have hord := (isKPotent_coe_unit_iff.mp hkp).2
        omega⟩
  left_inv u := Subtype.ext (Units.ext (QuaternionAlgebra.val_unitOfNormUnit _ _ _))
  right_inv x := Subtype.ext (QuaternionAlgebra.val_unitOfNormUnit _ _ _)

/-- For an odd prime `p` and any divisor/order `d ≥ 2`, the number of units in `(ℍ[ZMod p])ˣ` of
exact multiplicative order `d` equals `Quaternion.kPotentCount p (d + 1) -
ZMod.thetaCount p (d + 1) * (p * (p + 1))`. -/
theorem exactOrderQuatCount_eq_sub {p : ℕ} [Fact p.Prime] (hp : Odd p) {d : ℕ} (hd : 2 ≤ d) :
    exactOrderQuatCount p d =
      Quaternion.kPotentCount p (d + 1) - ZMod.thetaCount p (d + 1) * (p * (p + 1)) := by
  rw [exactOrderQuatCount_def, Nat.card_congr (exactOrderEquivKPotentNeZero hd),
    Nat.card_eq_fintype_card, Fintype.card_subtype,
    card_isKPotent_and_normSq_ne_zero p hp (by omega : 3 ≤ d + 1)]

end Counts

/-! ### 2. Divisor-order partition and general formula for `unitRootCount` -/

section DivisorSum

private def unitsPowEqOneEquiv {M : Type*} [Monoid M] {k : ℕ} (hk : 0 < k) :
    {u : Mˣ // u ^ k = 1} ≃ {x : M // x ^ k = 1} where
  toFun u := ⟨(u.1 : M), by rw [← Units.val_pow_eq_pow_val, u.2, Units.val_one]⟩
  invFun x :=
    ⟨{ val := x.1
       inv := x.1 ^ (k - 1)
       val_inv := by
         rw [← pow_succ', Nat.sub_add_cancel hk, x.2]
       inv_val := by
         rw [← pow_succ, Nat.sub_add_cancel hk, x.2] },
     Units.ext (by simp [x.2])⟩
  left_inv u := Subtype.ext (Units.ext rfl)
  right_inv x := Subtype.ext rfl

/-- For any prime `p` and positive exponent `k > 0`, the solutions of `x ^ k = 1` in `ℍ[ZMod p]`
partition by exact multiplicative order across the divisors `d ∈ k.divisors`. -/
theorem unitRootCount_eq_sum_divisors (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : 0 < k) :
    unitRootCount p k = ∑ d ∈ k.divisors, exactOrderQuatCount p d := by
  rw [unitRootCount_def, ← Nat.card_congr (unitsPowEqOneEquiv hk), Nat.card_eq_fintype_card,
    Fintype.card_subtype, ← sum_card_orderOf_eq_card_pow_eq_one hk.ne']
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [exactOrderQuatCount_eq_card_filter]

/-- For any odd prime `p` and positive exponent `k > 0`, the number of solutions to `x ^ k = 1` in
`ℍ[ZMod p]` equals
`1 + ∑ d ∈ k.divisors.erase 1, (kPotentCount p (d + 1) - ZMod.thetaCount p (d + 1) * (p *
(p + 1)))`. -/
theorem unitRootCount_eq_one_add_sum_divisors (p : ℕ) [Fact p.Prime] (hp : Odd p) {k : ℕ}
    (hk : 0 < k) :
    unitRootCount p k =
      1 +
        ∑ d ∈ k.divisors.erase 1,
          (Quaternion.kPotentCount p (d + 1) -
            ZMod.thetaCount p (d + 1) * (p * (p + 1))) := by
  have h1_mem : 1 ∈ k.divisors := Nat.one_mem_divisors.mpr hk.ne'
  rw [unitRootCount_eq_sum_divisors p hk,
    ← Finset.add_sum_erase k.divisors (exactOrderQuatCount p) h1_mem, exactOrderQuatCount_one]
  congr 1
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_ne1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hd).2
  exact exactOrderQuatCount_eq_sub hp (by omega : 2 ≤ d)

/-- Integer-cast formulation of `unitRootCount_eq_one_add_sum_divisors` (`p` an odd prime, `k > 0`),
free of truncated natural subtraction. -/
theorem coe_int_unitRootCount_eq (p : ℕ) [Fact p.Prime] (hp : Odd p) {k : ℕ} (hk : 0 < k) :
    (unitRootCount p k : ℤ) =
      1 +
        ∑ d ∈ k.divisors.erase 1,
          ((Quaternion.kPotentCount p (d + 1) : ℤ) -
            (ZMod.thetaCount p (d + 1) * (p * (p + 1)) : ℤ)) := by
  rw [unitRootCount_eq_one_add_sum_divisors p hp hk, Nat.cast_add, Nat.cast_one, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  have hd_ne1 : d ≠ 1 := (Finset.mem_erase.mp hd).1
  have hd_pos : 0 < d := Nat.pos_of_mem_divisors (Finset.mem_erase.mp hd).2
  have hle := thetaCount_mul_le_kPotentCount p hp (by omega : 3 ≤ d + 1)
  rw [Nat.cast_sub hle]
  push_cast
  rfl

end DivisorSum

/-! ### 3. Explicit evaluations of `unitRootCount` -/

section Examples

/-- In `ℍ[ZMod 3]`, the equation `x ^ 4 = 1` has `20` solutions. -/
theorem unitRootCount_three_four : unitRootCount 3 4 = 20 := by
  have hdiv : (4 : ℕ).divisors.erase 1 = {2, 4} := by decide
  have htheta5 : ZMod.thetaCount 3 5 = 0 := by
    rw [ZMod.thetaCount_five_eq_card_filter]
    decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp : Odd 3 := by decide
  rw [unitRootCount_eq_one_add_sum_divisors 3 hp (by decide : 0 < 4), hdiv,
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 4), kPotentCount_three 3 hp,
    ZMod.thetaCount_three 3 hp, kPotentCount_five_three, htheta5]
  rfl

private lemma charThree_sub_one_cube (x : ℍ[ZMod 3]) : (x - 1) ^ 3 = x ^ 3 - 1 := by
  have h3 : (3 : ℍ[ZMod 3]) = 0 := by
    ext <;> decide
  calc (x - 1) ^ 3 = (x - 1) * ((x - 1) * (x - 1)) := pow_three (x - 1)
    _ = x ^ 3 - (3 : ℍ[ZMod 3]) * (x * x) + (3 : ℍ[ZMod 3]) * x - 1 := by
        rw [pow_three]
        simp only [sub_mul, mul_sub, mul_one, one_mul]
        have h3x2 : (3 : ℍ[ZMod 3]) * (x * x) = x * x + x * x + x * x := by
          rw [show (3 : ℍ[ZMod 3]) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
        have h3x : (3 : ℍ[ZMod 3]) * x = x + x + x := by
          rw [show (3 : ℍ[ZMod 3]) = 1 + 1 + 1 by norm_num, add_mul, add_mul, one_mul]
        rw [h3x2, h3x]
        abel
    _ = x ^ 3 - 1 := by rw [h3, zero_mul, sub_zero, zero_mul, add_zero]

private lemma isKPotent_seven_and_normSq_ne_zero_neg_iff_four (x : ℍ[ZMod 3]) :
    IsKPotent 7 x ∧ Quaternion.normSq x ≠ 0 ↔
      IsKPotent 4 (-x) ∧ Quaternion.normSq (-x) ≠ 0 := by
  have hsq_zmod : ∀ a : ZMod 3, a ≠ 0 → a = 1 ∨ a = -1 := by decide
  have hm1_ne_1 : (-1 : ZMod 3) ≠ 1 := by decide
  have h2_eq_m1 : (2 : ZMod 3) = -1 := by decide
  have h21 : (-1 : ZMod 3) - 1 = 1 := by decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine ⟨fun ⟨hkp7, hn⟩ ↦ ?_, fun ⟨hkp4, hn_neg⟩ ↦ ?_⟩
  · obtain ⟨u, hu, hord6⟩ := (isKPotent_of_normSq_ne_zero_iff (by decide : 1 < 7) hn).mp hkp7
    have hu_ord : u ^ 6 = 1 := by
      have h := pow_orderOf_eq_one u
      rwa [hord6] at h
    have hx6 : x ^ 6 = 1 := by
      rw [← hu, ← Units.val_pow_eq_pow_val, hu_ord, Units.val_one]
    have hx2_ne1 : x ^ 2 ≠ 1 := by
      intro h2
      have hu2 : u ^ 2 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hu, h2, Units.val_one])
      have hdvd := orderOf_dvd_of_pow_eq_one hu2
      rw [hord6] at hdvd
      omega
    have hx3_ne1 : x ^ 3 ≠ 1 := by
      intro h3
      have hu3 : u ^ 3 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hu, h3, Units.val_one])
      have hdvd := orderOf_dvd_of_pow_eq_one hu3
      rw [hord6] at hdvd
      omega
    have hnil : IsNilpotent (x ^ 2 - 1) := by
      refine ⟨3, ?_⟩
      rw [charThree_sub_one_cube (x ^ 2), ← pow_mul, hx6, sub_self]
    have htr_sq : QuaternionAlgebra.reducedTrace (-1 : ZMod 3) 0 (-1) (x ^ 2) = -1 := by
      have htr0 := (isNilpotent_iff_normSq_and_reducedTrace.mp hnil).2
      rw [map_sub, QuaternionAlgebra.reducedTrace_one, h2_eq_m1] at htr0
      exact sub_eq_zero.mp htr0
    set t : ZMod 3 := QuaternionAlgebra.reducedTrace (-1 : ZMod 3) 0 (-1) x
    set n : ZMod 3 := Quaternion.normSq x
    have htr_ch : QuaternionAlgebra.reducedTrace (-1 : ZMod 3) 0 (-1) (x ^ 2) = t ^ 2 + n := by
      rw [sq_eq_reducedTrace_mul_sub_normSq, Quaternion.coe_mul_eq_smul, map_sub, map_smul,
        smul_eq_mul, ← sq,
        ← Quaternion.algebraMap_def, QuaternionAlgebra.reducedTrace_algebraMap, h2_eq_m1]
      ring
    rcases hsq_zmod n hn with hn1 | hnm1
    · have ht_sq : t ^ 2 = 1 := by
        rw [htr_sq, hn1] at htr_ch
        linear_combination -htr_ch + h21
      have hch : x ^ 2 = (t : ℍ[ZMod 3]) * x - ((n : ZMod 3) : ℍ[ZMod 3]) :=
        sq_eq_reducedTrace_mul_sub_normSq x
      have hx3_val :
          x ^ 3 = ((t ^ 2 - n : ZMod 3) : ℍ[ZMod 3]) * x - ((t * n : ZMod 3) : ℍ[ZMod 3]) := by
        calc x ^ 3 = x ^ 2 * x := pow_succ x 2
          _ = ((t : ℍ[ZMod 3]) * x - ((n : ZMod 3) : ℍ[ZMod 3])) * x := by rw [hch]
          _ = (t : ℍ[ZMod 3]) * ((t : ℍ[ZMod 3]) * x - ((n : ZMod 3) : ℍ[ZMod 3])) -
                ((n : ZMod 3) : ℍ[ZMod 3]) * x := by
              rw [sub_mul, mul_assoc, ← sq, hch]
          _ = ((t ^ 2 - n : ZMod 3) : ℍ[ZMod 3]) * x - ((t * n : ZMod 3) : ℍ[ZMod 3]) := by
              rw [mul_sub, ← mul_assoc, ← Quaternion.coe_mul, ← sq, ← Quaternion.coe_mul,
                Quaternion.coe_sub, sub_mul]
              abel
      rw [ht_sq, hn1, sub_self, Quaternion.coe_zero, zero_mul, zero_sub, mul_one] at hx3_val
      rcases sq_eq_one_iff.mp ht_sq with ht1 | htm1
      · rw [ht1, Quaternion.coe_one] at hx3_val
        have hneg_x3 : (-x) ^ 3 = 1 := by
          rw [neg_pow, Odd.neg_one_pow (by decide : Odd 3), hx3_val, neg_mul_neg, one_mul]
        refine ⟨isKPotent_four_iff.mpr ⟨?_, ?_, ?_⟩, by rwa [Quaternion.normSq_neg]⟩
        · rw [pow_succ, hneg_x3, one_mul]
        · intro hneg2
          have h1 : (-x) ^ 3 = -x := by rw [pow_succ, hneg2, ← sq, hneg2]
          have h2 : (-x : ℍ[ZMod 3]) = 1 := (hneg_x3.symm.trans h1).symm
          have hx_m1 : x = -1 := by
            have := congrArg Neg.neg h2
            simpa using this
          exact hx2_ne1 (by rw [hx_m1, neg_sq, one_pow])
        · intro hneg3
          have h2 : (-x : ℍ[ZMod 3]) = 1 := (hneg_x3.symm.trans hneg3).symm
          have hx_m1 : x = -1 := by
            have := congrArg Neg.neg h2
            simpa using this
          exact hx2_ne1 (by rw [hx_m1, neg_sq, one_pow])
      · exfalso
        rw [htm1, Quaternion.coe_neg, Quaternion.coe_one, neg_neg] at hx3_val
        exact hx3_ne1 hx3_val
    · exfalso
      rw [htr_sq, hnm1] at htr_ch
      have ht0 : t = 0 := eq_zero_of_pow_eq_zero (by linear_combination -htr_ch : t ^ 2 = 0)
      have hx2_eq1 : x ^ 2 = 1 := by
        rw [sq_eq_reducedTrace_mul_sub_normSq]
        change (t : ℍ[ZMod 3]) * x - ((n : ZMod 3) : ℍ[ZMod 3]) = 1
        rw [ht0, hnm1, Quaternion.coe_zero, zero_mul, zero_sub, Quaternion.coe_neg,
          Quaternion.coe_one, neg_neg]
      exact hx2_ne1 hx2_eq1
  · obtain ⟨u, hu, hord3⟩ :=
      (isKPotent_of_normSq_ne_zero_iff (by decide : 1 < 4) hn_neg).mp hkp4
    have hu_ord : u ^ 3 = 1 := by
      have h := pow_orderOf_eq_one u
      rwa [hord3] at h
    have hneg_x3 : (-x) ^ 3 = 1 := by
      rw [← hu, ← Units.val_pow_eq_pow_val, hu_ord, Units.val_one]
    have hx3 : x ^ 3 = -1 := by
      have h1 : -((-x) ^ 3) = -1 := congrArg Neg.neg hneg_x3
      have hneg_pow : (-x) ^ 3 = -(x ^ 3) := by
        rw [neg_pow, Odd.neg_one_pow (by decide : Odd 3), neg_one_mul]
      rw [hneg_pow, neg_neg] at h1
      exact h1
    have hx6 : x ^ 6 = 1 := by
      calc x ^ 6 = (x ^ 3) ^ 2 := by rw [← pow_mul]
        _ = (-1) ^ 2 := by rw [hx3]
        _ = 1 := by simp
    have hx2_ne1 : x ^ 2 ≠ 1 := by
      intro hx2
      have hneg2 : (-x) ^ 2 = 1 := by rw [neg_sq, hx2]
      have hneg_eq1 : -x = 1 := by
        calc -x = (-x) ^ 2 * (-x) := by rw [hneg2, one_mul]
          _ = (-x) ^ 3 := (pow_succ (-x) 2).symm
          _ = 1 := hneg_x3
      have hu1 : u = 1 := Units.ext (by rw [hu, hneg_eq1, Units.val_one])
      rw [hu1, orderOf_one] at hord3
      omega
    have hn : Quaternion.normSq x ≠ 0 := by rwa [Quaternion.normSq_neg] at hn_neg
    have hunit : IsUnit x := by
      rw [QuaternionAlgebra.isUnit_iff_normForm_isUnit, ← Quaternion.normSq_eq_normForm]
      exact hn.isUnit
    obtain ⟨v, rfl⟩ := hunit
    have hv6 : v ^ 6 = 1 := Units.ext (by rw [Units.val_pow_eq_pow_val, hx6, Units.val_one])
    have hv2 : v ^ 2 ≠ 1 := fun h ↦ hx2_ne1 (by rw [← Units.val_pow_eq_pow_val, h, Units.val_one])
    have hv3 : v ^ 3 ≠ 1 := by
      intro h
      have hv3_val : (v : ℍ[ZMod 3]) ^ 3 = 1 := by
        rw [← Units.val_pow_eq_pow_val, h, Units.val_one]
      have hm1_1 : (-1 : ℍ[ZMod 3]) = 1 := hx3.symm.trans hv3_val
      exact hm1_ne_1 (congrArg QuaternionAlgebra.re hm1_1)
    have hord_v : orderOf v = 6 := by
      have hdvd : orderOf v ∣ 6 := orderOf_dvd_of_pow_eq_one hv6
      have hpos : 0 < orderOf v := orderOf_pos v
      have hle : orderOf v ≤ 6 := Nat.le_of_dvd (by decide) hdvd
      have hv_ord : v ^ orderOf v = 1 := pow_orderOf_eq_one v
      obtain h1 | h2 | h3 | h4 | h5 | h6 :
          orderOf v = 1 ∨ orderOf v = 2 ∨ orderOf v = 3 ∨ orderOf v = 4 ∨
            orderOf v = 5 ∨ orderOf v = 6 := by omega
      · exfalso
        rw [orderOf_eq_one_iff] at h1
        exact hv2 (by rw [h1, one_pow])
      · exfalso
        rw [h2] at hv_ord
        exact hv2 hv_ord
      · exfalso
        rw [h3] at hv_ord
        exact hv3 hv_ord
      · exfalso
        rw [h4] at hdvd
        norm_num at hdvd
      · exfalso
        rw [h5] at hdvd
        norm_num at hdvd
      · exact h6
    exact ⟨isKPotent_coe_unit_iff.mpr ⟨by decide, hord_v⟩, hn⟩

/-- In `ℍ[ZMod 3]`, there are `8` elements of nonzero norm that are `7`-potent. -/
theorem card_isKPotent_seven_and_normSq_ne_zero_three :
    (Finset.univ.filter fun x : ℍ[ZMod 3] ↦ IsKPotent 7 x ∧ Quaternion.normSq x ≠ 0).card = 8 := by
  have htheta4 : ZMod.thetaCount 3 4 = 0 := by
    rw [ZMod.thetaCount_four_eq_card_filter]
    decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp : Odd 3 := by decide
  have hcard4 :
      (Finset.univ.filter fun x : ℍ[ZMod 3] ↦ IsKPotent 4 x ∧ Quaternion.normSq x ≠ 0).card = 8 :=
    by
      rw [card_isKPotent_and_normSq_ne_zero 3 hp (by decide : 3 ≤ 4), kPotentCount_four_three,
        htheta4, zero_mul, Nat.sub_zero]
  rw [← hcard4]
  refine Finset.card_nbij' (fun x ↦ -x) (fun x ↦ -x) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (isKPotent_seven_and_normSq_ne_zero_neg_iff_four x).mp hx
  · intro x hx
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact (isKPotent_seven_and_normSq_ne_zero_neg_iff_four (-x)).mpr (by simpa using hx)
  · intro x _
    exact neg_neg x
  · intro x _
    exact neg_neg x

/-- In `ℍ[ZMod 3]`, the equation `x ^ 6 = 1` has `30` solutions. -/
theorem unitRootCount_three_six : unitRootCount 3 6 = 30 := by
  have hdiv : (6 : ℕ).divisors.erase 1 = {2, 3, 6} := by decide
  have htheta4 : ZMod.thetaCount 3 4 = 0 := by
    rw [ZMod.thetaCount_four_eq_card_filter]
    decide
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hp : Odd 3 := by decide
  have hsub7 :
      Quaternion.kPotentCount 3 7 - ZMod.thetaCount 3 7 * (3 * (3 + 1)) = 8 := by
    rw [← card_isKPotent_and_normSq_ne_zero 3 hp (by decide : 3 ≤ 7),
      card_isKPotent_seven_and_normSq_ne_zero_three]
  rw [unitRootCount_eq_one_add_sum_divisors 3 hp (by decide : 0 < 6), hdiv,
    Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 6} : Finset ℕ)),
    Finset.sum_pair (by decide : (3 : ℕ) ≠ 6), kPotentCount_three 3 hp,
    ZMod.thetaCount_three 3 hp, kPotentCount_four_three, htheta4, hsub7]
  rfl

/-- In `ℍ[ZMod 5]`, the equation `x ^ 4 = 1` has `184` solutions. -/
theorem unitRootCount_five_four : unitRootCount 5 4 = 184 := by
  have hdiv : (4 : ℕ).divisors.erase 1 = {2, 4} := by decide
  have htheta5 : ZMod.thetaCount 5 5 = 2 := by
    rw [ZMod.thetaCount_five_eq_card_filter]
    decide
  have : Fact (Nat.Prime 5) := ⟨Nat.prime_five⟩
  have hp : Odd 5 := by decide
  rw [unitRootCount_eq_one_add_sum_divisors 5 hp (by decide : 0 < 4), hdiv,
    Finset.sum_pair (by decide : (2 : ℕ) ≠ 4), kPotentCount_three 5 hp,
    ZMod.thetaCount_three 5 hp, kPotentCount_five_five, htheta5]
  rfl

end Examples

end Quaternion

end Papers.arxiv_2412_02652

end
