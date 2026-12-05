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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2405_08433.Basic

import PaperLib.GroupTheory.SpecificGroups.Quaternion
import Mathlib.Tactic

/-!
# Counterexamples for $2$-Groups: $G_2(n)$, Dihedral $2$-Groups, and $Q_8$

This module formalizes Section 3 (`main.tex`, lines 206–225) of
Chiara Nicotera, *"On finite groups in which the twisted conjugacy classes of the unit element are
subgroups"* (`arXiv:2405.08433`), strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

In contrast to odd primes $p$, the natural $2$-group analogue $G_2(n)$ of $G(n, p)$ admits an
automorphism $\varphi$ with $[G_2(n), \varphi] \not\le G_2(n)$, as do the dihedral $2$-groups
$D_{2^n}$ ($n > 2$) and the quaternion group $Q_8$ (with center-fixing witnesses for $D_8$ and
$Q_8$).

## Main declarations

- **2-group analogue `NicoteraTwoGroup`**:
  `three_pow_two_pow_modEq`, `three_pow_two_pow_sub_one_zmod`, `nicoteraTwoAction`,
  `nicoteraTwoAction_apply`, `NicoteraTwoGroup`, `NicoteraTwoGroup.x`, `NicoteraTwoGroup.c₀`,
  `NicoteraTwoGroup.conj_inl_x`, `NicoteraTwoGroup.nat_card`, `NicoteraTwoGroup.finite`,
  `NicoteraTwoGroup.isPGroup`, `NicoteraTwoGroup.x_mul_inl_pow_two_pow`, `nicoteraTwoAut`,
  `twistedUnitClass_nicoteraTwoAut_eq`, `twistedUnitClass_nicoteraTwoAut_subset`,
  `natCard_twistedUnitClass_nicoteraTwoAut_le`, `c₀_mem_twistedUnitClass_nicoteraTwoAut`,
  `not_isTwistedUnitSubgroup_nicoteraTwoAut`, `not_hasTwistedUnitSubgroupProperty_nicoteraTwoGroup`.
- **Dihedral 2-groups $D_{2^n}$ ($n > 2$) and $D_8$**:
  `dihedralTwoPowAut`, `twistedUnitClass_dihedralTwoPowAut`,
  `natCard_twistedUnitClass_dihedralTwoPowAut_le`,
  `not_isTwistedUnitSubgroup_dihedralTwoPowAut_of_three_le`,
  `not_isTwistedUnitSubgroup_dihedralTwoPowAut`,
  `not_hasTwistedUnitSubgroupProperty_dihedralTwoPow`, `dihedralFourAut`,
  `dihedralFourAut_eqOn_center`, `not_isTwistedUnitSubgroup_dihedralFourAut`,
  `not_hasTwistedUnitSubgroupProperty_dihedralFour`.
- **Quaternion group $Q_8$**:
  `quaternionTwoAut`, `quaternionTwoAut_eqOn_center`,
  `twistedUnitClass_quaternionTwoAut`, `not_isTwistedUnitSubgroup_quaternionTwoAut`,
  `not_hasTwistedUnitSubgroupProperty_quaternionTwo`.

## Source correspondence

- `main.tex` (Section 3, lines 210–224):
  - Lines 210–217 ($2$-group analogue $G_2(n)$): `three_pow_two_pow_modEq`, `nicoteraTwoAction`,
    `NicoteraTwoGroup`, `NicoteraTwoGroup.x_mul_inl_pow_two_pow`, `nicoteraTwoAut`,
    `twistedUnitClass_nicoteraTwoAut_subset`, `natCard_twistedUnitClass_nicoteraTwoAut_le`,
    `not_isTwistedUnitSubgroup_nicoteraTwoAut`,
    `not_hasTwistedUnitSubgroupProperty_nicoteraTwoGroup`.
  - Lines 220–223 (dihedral $2$-groups $D_{2^n}$ for $n > 2$ and $D_8$):
    `dihedralTwoPowAut`, `twistedUnitClass_dihedralTwoPowAut`,
    `not_isTwistedUnitSubgroup_dihedralTwoPowAut`,
    `not_hasTwistedUnitSubgroupProperty_dihedralTwoPow`, `dihedralFourAut`,
    `dihedralFourAut_eqOn_center`, `not_isTwistedUnitSubgroup_dihedralFourAut`.
  - Lines 223–224 (quaternion group $Q_8$): `quaternionTwoAut`,
    `quaternionTwoAut_eqOn_center`, `twistedUnitClass_quaternionTwoAut`,
    `not_isTwistedUnitSubgroup_quaternionTwoAut`,
    `not_hasTwistedUnitSubgroupProperty_quaternionTwo`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_08433

/-! ### 1. Cyclic Group Lift Helpers and $2$-Adic Congruences -/

private def zmodHomOfPowEqOne {G : Type*} [Group G] {m : ℕ} (g : G) (hg : g ^ m = 1) :
    Multiplicative (ZMod m) →* G :=
  (ZMod.lift m
    ⟨zmultiplesHom (Additive G) (Additive.ofMul g), by
      have hadd := congrArg Additive.ofMul hg
      simpa [zmultiplesHom_apply, ofMul_pow] using hadd⟩).toMultiplicativeLeft

private lemma zmodHomOfPowEqOne_ofAdd_intCast {G : Type*} [Group G] {m : ℕ} (g : G)
    (hg : g ^ m = 1) (z : ℤ) :
    zmodHomOfPowEqOne g hg (Multiplicative.ofAdd (z : ZMod m)) = g ^ z := by
  let f : {h : ℤ →+ Additive G // h (m : ℤ) = 0} :=
    ⟨zmultiplesHom (Additive G) (Additive.ofMul g), by
      have hadd := congrArg Additive.ofMul hg
      simpa [zmultiplesHom_apply, ofMul_pow] using hadd⟩
  have h := congrArg Additive.toMul (ZMod.lift_coe m f z)
  simp [zmodHomOfPowEqOne, zmultiplesHom_apply]

private lemma zmodHomOfPowEqOne_ofAdd_one {G : Type*} [Group G] {m : ℕ} (g : G) (hg : g ^ m = 1) :
    zmodHomOfPowEqOne g hg (Multiplicative.ofAdd 1) = g := by
  have h := zmodHomOfPowEqOne_ofAdd_intCast g hg 1
  simpa using h

/-- For every integer $k \ge 1$, $3^{2^k} \equiv 1 \pmod{2^{k + 2}}$. -/
theorem three_pow_two_pow_modEq (k : ℕ) (hk : 1 ≤ k) :
    3 ^ (2 ^ k) ≡ 1 [MOD 2 ^ (k + 2)] := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hZ : (3 : ℤ) ^ (2 ^ k) ≡ 1 [ZMOD (2 : ℤ) ^ (k + 2)] := by exact_mod_cast ih
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hZ.symm
    have h3 : (3 : ℤ) ^ (2 ^ k) = 1 + (2 : ℤ) ^ (k + 2) * q := by linarith
    have hsq :
        (3 : ℤ) ^ (2 ^ (k + 1)) =
          1 + (2 : ℤ) ^ (k + 3) * (q + (2 : ℤ) ^ (k + 1) * q ^ 2) := by
      rw [pow_succ, pow_mul, h3]
      have hpow : (2 : ℤ) ^ (k + 2) * 2 = (2 : ℤ) ^ (k + 3) := by
        rw [← pow_succ]
      have hpow2 : ((2 : ℤ) ^ (k + 2)) ^ 2 = (2 : ℤ) ^ (k + 3) * (2 : ℤ) ^ (k + 1) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      calc (1 + (2 : ℤ) ^ (k + 2) * q) ^ 2
          = 1 + ((2 : ℤ) ^ (k + 2) * 2) * q + ((2 : ℤ) ^ (k + 2)) ^ 2 * q ^ 2 := by ring
        _ = 1 + (2 : ℤ) ^ (k + 3) * q + ((2 : ℤ) ^ (k + 3) * (2 : ℤ) ^ (k + 1)) * q ^ 2 := by
          rw [hpow, hpow2]
        _ = 1 + (2 : ℤ) ^ (k + 3) * (q + (2 : ℤ) ^ (k + 1) * q ^ 2) := by ring
    have hdvd : (2 : ℤ) ^ (k + 3) ∣ (3 : ℤ) ^ (2 ^ (k + 1)) - 1 :=
      ⟨q + (2 : ℤ) ^ (k + 1) * q ^ 2, by linarith⟩
    have hmodZ : (3 : ℤ) ^ (2 ^ (k + 1)) ≡ 1 [ZMOD (2 : ℤ) ^ (k + 1 + 2)] :=
      (Int.modEq_iff_dvd.mpr hdvd).symm
    exact_mod_cast hmodZ

/-- For every $n \ge 2$, $3^{2^{n - 1}} = 1$ in $\mathbb{Z}/2^n\mathbb{Z}$. -/
theorem three_pow_two_pow_sub_one_zmod (n : ℕ) (hn : 2 ≤ n) :
    (3 : ZMod (2 ^ n)) ^ (2 ^ (n - 1)) = 1 := by
  have hk : 1 ≤ n - 1 := by omega
  have hmod : 3 ^ (2 ^ (n - 1)) ≡ 1 [MOD 2 ^ n] :=
    (three_pow_two_pow_modEq (n - 1) hk).of_dvd (Nat.pow_dvd_pow 2 (by omega))
  have hcast := (ZMod.natCast_eq_natCast_iff (3 ^ (2 ^ (n - 1))) 1 (2 ^ n)).mpr hmod
  simpa using hcast

/-! ### 2. The $2$-Group Analogue $G_2(n)$ (`main.tex:210-217`) -/

private def prodScaleTwoMulAut {m : ℕ} (u : (ZMod m)ˣ) :
    MulAut (Multiplicative (ZMod m × ZMod m)) where
  toFun c := Multiplicative.ofAdd
    ((u : ZMod m) * (Multiplicative.toAdd c).1, (u : ZMod m) * (Multiplicative.toAdd c).2)
  invFun c := Multiplicative.ofAdd
    (((u⁻¹ : (ZMod m)ˣ) : ZMod m) * (Multiplicative.toAdd c).1,
     ((u⁻¹ : (ZMod m)ˣ) : ZMod m) * (Multiplicative.toAdd c).2)
  left_inv c := by
    apply Multiplicative.toAdd.injective
    ext <;> simp [← mul_assoc]
  right_inv c := by
    apply Multiplicative.toAdd.injective
    ext <;> simp [← mul_assoc]
  map_mul' c₁ c₂ := by
    apply Multiplicative.toAdd.injective
    ext <;> simp [mul_add]

private def prodScaleTwoAutHom (m : ℕ) :
    (ZMod m)ˣ →* MulAut (Multiplicative (ZMod m × ZMod m)) where
  toFun := prodScaleTwoMulAut
  map_one' := by ext c <;> simp [prodScaleTwoMulAut]
  map_mul' u v := by ext c <;> simp [prodScaleTwoMulAut, mul_assoc]

private def nicoteraTwoUnit (n : ℕ) : (ZMod (2 ^ n))ˣ :=
  ZMod.unitOfCoprime 3 (Nat.Coprime.pow_right n (by decide))

private lemma coe_nicoteraTwoUnit (n : ℕ) :
    ((nicoteraTwoUnit n : (ZMod (2 ^ n))ˣ) : ZMod (2 ^ n)) = 3 := by
  rw [nicoteraTwoUnit, ZMod.coe_unitOfCoprime]
  norm_num

private lemma nicoteraTwoUnit_inv_pow_eq_one (n : ℕ) (hn : 2 ≤ n) :
    ((nicoteraTwoUnit n)⁻¹) ^ (2 ^ (n - 1)) = 1 := by
  rw [inv_pow, inv_eq_one]
  ext
  rw [Units.val_pow_eq_pow_val, coe_nicoteraTwoUnit, Units.val_one]
  exact three_pow_two_pow_sub_one_zmod n hn

private def nicoteraTwoUnitLift (n : ℕ) (hn : 2 ≤ n) :
    Multiplicative (ZMod (2 ^ (n - 1))) →* (ZMod (2 ^ n))ˣ :=
  zmodHomOfPowEqOne (nicoteraTwoUnit n)⁻¹ (nicoteraTwoUnit_inv_pow_eq_one n hn)

/-- Conjugation action $\mathbb{Z}/2^{n-1}\mathbb{Z} \to
\mathrm{Aut}(\mathbb{Z}/2^n\mathbb{Z} \times \mathbb{Z}/2^n\mathbb{Z})$ sending the generator
`Multiplicative.ofAdd 1` to scaling by $3^{-1}$, so that right conjugation by
`SemidirectProduct.inr (Multiplicative.ofAdd 1)` raises elements of the base to the $3$-rd power. -/
def nicoteraTwoAction (n : ℕ) (hn : 2 ≤ n) :
    Multiplicative (ZMod (2 ^ (n - 1))) →*
      MulAut (Multiplicative (ZMod (2 ^ n) × ZMod (2 ^ n))) :=
  (prodScaleTwoAutHom (2 ^ n)).comp (nicoteraTwoUnitLift n hn)

private lemma mul_prod_eq_pow_three {m : ℕ} (c : Multiplicative (ZMod m × ZMod m)) :
    Multiplicative.ofAdd ((3 : ZMod m) * (Multiplicative.toAdd c).1,
      (3 : ZMod m) * (Multiplicative.toAdd c).2) = c ^ 3 := by
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_ofAdd]
  ext <;> simp [nsmul_eq_mul]

private lemma nicoteraTwoAction_ofAdd_neg_one (n : ℕ) (hn : 2 ≤ n)
    (c : Multiplicative (ZMod (2 ^ n) × ZMod (2 ^ n))) :
    nicoteraTwoAction n hn (Multiplicative.ofAdd (-1)) c = c ^ 3 := by
  have h1 :
      nicoteraTwoUnitLift n hn (Multiplicative.ofAdd (-1)) = nicoteraTwoUnit n := by
    rw [ofAdd_neg, map_inv, nicoteraTwoUnitLift, zmodHomOfPowEqOne_ofAdd_one, inv_inv]
  change prodScaleTwoMulAut (nicoteraTwoUnitLift n hn (Multiplicative.ofAdd (-1))) c = c ^ 3
  rw [h1]
  simp only [prodScaleTwoMulAut, MulEquiv.coe_mk, Equiv.coe_fn_mk, coe_nicoteraTwoUnit]
  exact mul_prod_eq_pow_three c

/-- Evaluation of `nicoteraTwoAction`: acting by `y` raises any base element `c` to the power
$3^{\mathrm{val}(y^{-1})}$. -/
@[simp, grind =]
theorem nicoteraTwoAction_apply (n : ℕ) (hn : 2 ≤ n)
    (y : Multiplicative (ZMod (2 ^ (n - 1))))
    (c : Multiplicative (ZMod (2 ^ n) × ZMod (2 ^ n))) :
    nicoteraTwoAction n hn y c = c ^ (3 ^ (Multiplicative.toAdd y⁻¹).val) := by
  set r : ℕ := (Multiplicative.toAdd y⁻¹).val
  have hy : y = (Multiplicative.ofAdd (-1 : ZMod (2 ^ (n - 1)))) ^ r := by
    apply Multiplicative.toAdd.injective
    rw [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_neg_one]
    have hr : (r : ZMod (2 ^ (n - 1))) = Multiplicative.toAdd y⁻¹ := by
      simp [r]
    rw [hr, toAdd_inv, neg_neg]
  rw [hy, map_pow]
  induction r with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', pow_succ', MulAut.mul_apply, ih, nicoteraTwoAction_ofAdd_neg_one, ← pow_mul,
      mul_comm 3 (3 ^ k)]

/-- Evaluation of the inverse of `nicoteraTwoAction` at `y` raises `c` to
$3^{\mathrm{val}(y)}$. -/
theorem inv_nicoteraTwoAction_apply (n : ℕ) (hn : 2 ≤ n)
    (y : Multiplicative (ZMod (2 ^ (n - 1))))
    (c : Multiplicative (ZMod (2 ^ n) × ZMod (2 ^ n))) :
    (nicoteraTwoAction n hn y)⁻¹ c = c ^ (3 ^ (Multiplicative.toAdd y).val) := by
  rw [← map_inv, nicoteraTwoAction_apply, inv_inv]

/-- Evaluation of `(nicoteraTwoAction n hn (Multiplicative.ofAdd 1))⁻¹` raises `c` to `c ^ 3`. -/
theorem inv_nicoteraTwoAction_ofAdd_one (n : ℕ) (hn : 2 ≤ n)
    (c : Multiplicative (ZMod (2 ^ n) × ZMod (2 ^ n))) :
    (nicoteraTwoAction n hn (Multiplicative.ofAdd 1))⁻¹ c = c ^ 3 := by
  have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero (n - 1) (by decide)⟩
  have h1 : (1 : ℕ) < 2 ^ (n - 1) := by
    have : 2 ^ 1 ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [inv_nicoteraTwoAction_apply, toAdd_ofAdd, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt h1,
    pow_one]

/-- **$2$-group analogue**
$G_2(n) = (\mathbb{Z}/2^n\mathbb{Z} \times \mathbb{Z}/2^n\mathbb{Z}) \rtimes
(\mathbb{Z}/2^{n-1}\mathbb{Z})$ with $c^x = c^3$ for $n \ge 2$. -/
abbrev NicoteraTwoGroup (n : ℕ) (hn : 2 ≤ n) : Type :=
  Multiplicative (ZMod (2 ^ n) × ZMod (2 ^ n)) ⋊[nicoteraTwoAction n hn]
    Multiplicative (ZMod (2 ^ (n - 1)))

namespace NicoteraTwoGroup

/-- Canonical acting generator $x = \mathrm{inr}(\mathrm{ofAdd}\, 1)$ of order $2^{n - 1}$ in
$G_2(n)$. -/
def x (n : ℕ) (hn : 2 ≤ n) : NicoteraTwoGroup n hn :=
  SemidirectProduct.inr (Multiplicative.ofAdd 1)

/-- Definitional unfolding of `NicoteraTwoGroup.x`. -/
theorem x_def (n : ℕ) (hn : 2 ≤ n) :
    x n hn = SemidirectProduct.inr (Multiplicative.ofAdd 1) := by rfl

/-- Left coordinate of `NicoteraTwoGroup.x`. -/
@[simp, grind =]
theorem left_x (n : ℕ) (hn : 2 ≤ n) : (x n hn).left = 1 := by rfl

/-- Right coordinate of `NicoteraTwoGroup.x`. -/
@[simp, grind =]
theorem right_x (n : ℕ) (hn : 2 ≤ n) :
    (x n hn).right = Multiplicative.ofAdd (1 : ZMod (2 ^ (n - 1))) := by rfl

/-- Canonical element $c_0 = \mathrm{inl}(\mathrm{ofAdd}(1, 0))$ of order $2^n$ in the abelian
base subgroup of $G_2(n)$. -/
def c₀ (n : ℕ) (hn : 2 ≤ n) : NicoteraTwoGroup n hn :=
  SemidirectProduct.inl (Multiplicative.ofAdd ((1 : ZMod (2 ^ n)), 0))

/-- Definitional unfolding of `NicoteraTwoGroup.c₀`. -/
theorem c₀_def (n : ℕ) (hn : 2 ≤ n) :
    c₀ n hn = SemidirectProduct.inl (Multiplicative.ofAdd ((1 : ZMod (2 ^ n)), 0)) := by rfl

/-- Left coordinate of `NicoteraTwoGroup.c₀`. -/
@[simp, grind =]
theorem left_c₀ (n : ℕ) (hn : 2 ≤ n) :
    (c₀ n hn).left = Multiplicative.ofAdd ((1 : ZMod (2 ^ n)), (0 : ZMod (2 ^ n))) := by rfl

/-- Right coordinate of `NicoteraTwoGroup.c₀`. -/
@[simp, grind =]
theorem right_c₀ (n : ℕ) (hn : 2 ≤ n) : (c₀ n hn).right = 1 := by rfl

/-- Cardinality of `NicoteraTwoGroup n hn`: $|G_2(n)| = 2^{3n - 1}$. -/
theorem nat_card (n : ℕ) (hn : 2 ≤ n) :
    Nat.card (NicoteraTwoGroup n hn) = 2 ^ (3 * n - 1) := by
  rw [SemidirectProduct.card, Nat.card_congr Multiplicative.toAdd,
    Nat.card_congr Multiplicative.toAdd, Nat.card_prod, Nat.card_zmod, Nat.card_zmod,
    ← pow_add, ← pow_add]
  congr 1
  omega

/-- `NicoteraTwoGroup n hn` is finite. -/
instance finite (n : ℕ) (hn : 2 ≤ n) : Finite (NicoteraTwoGroup n hn) :=
  Nat.finite_of_card_ne_zero (by rw [nat_card n hn]; positivity)

/-- `NicoteraTwoGroup n hn` is a finite $2$-group. -/
theorem isPGroup (n : ℕ) (hn : 2 ≤ n) : IsPGroup 2 (NicoteraTwoGroup n hn) :=
  IsPGroup.of_card (nat_card n hn)

/-- Right conjugation of any base element $\mathrm{inl}(c)$ by $x$ gives $\mathrm{inl}(c^3)$. -/
theorem conj_inl_x (n : ℕ) (hn : 2 ≤ n)
    (c : Multiplicative (ZMod (2 ^ n) × ZMod (2 ^ n))) :
    (x n hn)⁻¹ * SemidirectProduct.inl c * x n hn = SemidirectProduct.inl (c ^ 3) := by
  rw [x_def, ← SemidirectProduct.inr.map_inv, ← SemidirectProduct.inl_aut_inv,
    inv_nicoteraTwoAction_ofAdd_one]

/-- Commutation relation $\mathrm{inl}(c) \cdot x = x \cdot \mathrm{inl}(c^3)$. -/
theorem inl_mul_x (n : ℕ) (hn : 2 ≤ n)
    (c : Multiplicative (ZMod (2 ^ n) × ZMod (2 ^ n))) :
    SemidirectProduct.inl c * x n hn = x n hn * SemidirectProduct.inl (c ^ 3) := by
  rw [← conj_inl_x n hn c]
  group

/-- Right conjugation of $\mathrm{inl}(c)$ by $x^k$ gives $\mathrm{inl}(c^{3^k})$. -/
theorem conj_inl_x_pow (n : ℕ) (hn : 2 ≤ n)
    (c : Multiplicative (ZMod (2 ^ n) × ZMod (2 ^ n))) (k : ℕ) :
    ((x n hn) ^ k)⁻¹ * SemidirectProduct.inl c * (x n hn) ^ k =
      SemidirectProduct.inl (c ^ (3 ^ k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    calc ((x n hn) ^ (k + 1))⁻¹ * SemidirectProduct.inl c * (x n hn) ^ (k + 1)
        = (x n hn)⁻¹ * (((x n hn) ^ k)⁻¹ * SemidirectProduct.inl c * (x n hn) ^ k) *
            x n hn := by
          rw [pow_succ, mul_inv_rev]
          group
      _ = (x n hn)⁻¹ * SemidirectProduct.inl (c ^ (3 ^ k)) * x n hn := by rw [ih]
      _ = SemidirectProduct.inl ((c ^ (3 ^ k)) ^ 3) := conj_inl_x n hn _
      _ = SemidirectProduct.inl (c ^ (3 ^ (k + 1))) := by rw [← pow_mul, pow_succ]

/-- Commutation relation $\mathrm{inl}(c) \cdot x^k = x^k \cdot \mathrm{inl}(c^{3^k})$. -/
theorem inl_mul_x_pow (n : ℕ) (hn : 2 ≤ n)
    (c : Multiplicative (ZMod (2 ^ n) × ZMod (2 ^ n))) (k : ℕ) :
    SemidirectProduct.inl c * (x n hn) ^ k =
      (x n hn) ^ k * SemidirectProduct.inl (c ^ (3 ^ k)) := by
  rw [← conj_inl_x_pow n hn c k]
  group

/-- Every element of the base subgroup has order dividing $2^n$. -/
theorem inl_pow_two_pow_eq_one (n : ℕ) (hn : 2 ≤ n)
    (c : Multiplicative (ZMod (2 ^ n) × ZMod (2 ^ n))) :
    (SemidirectProduct.inl c : NicoteraTwoGroup n hn) ^ (2 ^ n) = 1 := by
  rw [← map_pow, ← SemidirectProduct.inl.map_one]
  congr 1
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  have h0 : (2 : ZMod (2 ^ n)) ^ n = 0 := by
    rw [show (2 : ZMod (2 ^ n)) ^ n = ((2 ^ n : ℕ) : ZMod (2 ^ n)) by push_cast; rfl,
      ZMod.natCast_self]
  ext <;> simp [nsmul_eq_mul, h0]

/-- The canonical base element `NicoteraTwoGroup.c₀` has order $2^n$. -/
theorem orderOf_c₀ (n : ℕ) (hn : 2 ≤ n) : orderOf (c₀ n hn) = 2 ^ n := by
  have hm : 2 ^ n ≠ 0 := pow_ne_zero n (by decide)
  have : NeZero (2 ^ n) := ⟨hm⟩
  rw [c₀_def, orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective,
    orderOf_eq_iff (Nat.pos_of_ne_zero hm)]
  refine ⟨?_, fun k hk1 hk0 hpow ↦ ?_⟩
  · apply Multiplicative.toAdd.injective
    ext <;> simp
  · have h1 := congrArg (fun z ↦ (Multiplicative.toAdd z).1) hpow
    simp only [toAdd_pow, toAdd_ofAdd, toAdd_one, Prod.fst_zero] at h1
    change k • (1 : ZMod (2 ^ n)) = 0 at h1
    rw [nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at h1
    exact absurd (Nat.le_of_dvd hk0 h1) (not_le.mpr hk1)

/-- The acting generator `NicoteraTwoGroup.x` has order $2^{n - 1}$. -/
theorem orderOf_x (n : ℕ) (hn : 2 ≤ n) : orderOf (x n hn) = 2 ^ (n - 1) := by
  have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero (n - 1) (by decide)⟩
  rw [x_def, orderOf_injective SemidirectProduct.inr SemidirectProduct.inr_injective]
  change addOrderOf (1 : ZMod (2 ^ (n - 1))) = 2 ^ (n - 1)
  exact ZMod.addOrderOf_one (2 ^ (n - 1))

/-- Power formula in $G_2(n)$ (`main.tex:212-214`): for every $c$ in the base and every
$t \ge 1$, there exists $h \in \mathbb{N}$ such that
$(x \cdot \mathrm{inl}(c))^{2^t} = x^{2^t} \cdot \mathrm{inl}(c)^{2^{t + 1} h}$. -/
theorem x_mul_inl_pow_two_pow (n : ℕ) (hn : 2 ≤ n)
    (c : Multiplicative (ZMod (2 ^ n) × ZMod (2 ^ n))) {t : ℕ} (ht : 1 ≤ t) :
    ∃ h : ℕ,
      (x n hn * SemidirectProduct.inl c) ^ (2 ^ t) =
        (x n hn) ^ (2 ^ t) * (SemidirectProduct.inl c) ^ (2 ^ (t + 1) * h) := by
  induction t, ht using Nat.le_induction with
  | base =>
    refine ⟨1, ?_⟩
    calc (x n hn * SemidirectProduct.inl c) ^ (2 ^ 1)
        = x n hn * (SemidirectProduct.inl c * x n hn) * SemidirectProduct.inl c := by
          rw [pow_one, sq]; group
      _ = x n hn * (x n hn * SemidirectProduct.inl (c ^ 3)) * SemidirectProduct.inl c := by
          rw [inl_mul_x]
      _ = (x n hn) ^ (2 ^ 1) * (SemidirectProduct.inl c) ^ (2 ^ (1 + 1) * 1) := by
          rw [pow_one, sq, mul_assoc, mul_assoc, ← map_mul, ← pow_succ,
            show (3 + 1 : ℕ) = 2 ^ (1 + 1) * 1 by decide, map_pow, mul_assoc]
  | succ t ht ih =>
    obtain ⟨h, hh⟩ := ih
    have heven : Even (3 ^ (2 ^ t) + 1) := by
      have hodd : Odd (3 ^ (2 ^ t)) := Odd.pow (by decide)
      exact hodd.add_one
    obtain ⟨m, hm⟩ := heven
    refine ⟨h * m, ?_⟩
    have hpow2 :
        (x n hn * SemidirectProduct.inl c) ^ (2 ^ (t + 1)) =
          ((x n hn * SemidirectProduct.inl c) ^ (2 ^ t)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow2, hh, sq]
    have hcomm :
        (SemidirectProduct.inl (φ := nicoteraTwoAction n hn) c) ^ (2 ^ (t + 1) * h) *
            (x n hn) ^ (2 ^ t) =
          (x n hn) ^ (2 ^ t) *
            (SemidirectProduct.inl (φ := nicoteraTwoAction n hn) c) ^
              (2 ^ (t + 1) * h * 3 ^ (2 ^ t)) := by
      rw [← map_pow, inl_mul_x_pow, ← pow_mul, ← map_pow]
    calc ((x n hn) ^ (2 ^ t) * (SemidirectProduct.inl c) ^ (2 ^ (t + 1) * h)) *
          ((x n hn) ^ (2 ^ t) * (SemidirectProduct.inl c) ^ (2 ^ (t + 1) * h))
        = (x n hn) ^ (2 ^ t) *
            ((SemidirectProduct.inl c) ^ (2 ^ (t + 1) * h) * (x n hn) ^ (2 ^ t)) *
            (SemidirectProduct.inl c) ^ (2 ^ (t + 1) * h) := by group
      _ = (x n hn) ^ (2 ^ t) *
            ((x n hn) ^ (2 ^ t) *
              (SemidirectProduct.inl c) ^ (2 ^ (t + 1) * h * 3 ^ (2 ^ t))) *
            (SemidirectProduct.inl c) ^ (2 ^ (t + 1) * h) := by rw [hcomm]
      _ = ((x n hn) ^ (2 ^ t) * (x n hn) ^ (2 ^ t)) *
            ((SemidirectProduct.inl c) ^ (2 ^ (t + 1) * h * 3 ^ (2 ^ t)) *
              (SemidirectProduct.inl c) ^ (2 ^ (t + 1) * h)) := by group
      _ = (x n hn) ^ (2 ^ (t + 1)) *
            (SemidirectProduct.inl c) ^ (2 ^ (t + 1) * h * (3 ^ (2 ^ t) + 1)) := by
          rw [← pow_add, ← two_mul, ← pow_succ', ← pow_add, ← mul_add_one]
      _ = (x n hn) ^ (2 ^ (t + 1)) * (SemidirectProduct.inl c) ^ (2 ^ (t + 1 + 1) * (h * m)) := by
          congr 2
          rw [hm, ← two_mul, pow_succ]
          ring

/-- For every base element $c$, $(x \cdot \mathrm{inl}(c))^{2^{n - 1}} = 1$. -/
theorem x_mul_inl_pow_two_pow_sub_one (n : ℕ) (hn : 2 ≤ n)
    (c : Multiplicative (ZMod (2 ^ n) × ZMod (2 ^ n))) :
    (x n hn * SemidirectProduct.inl c) ^ (2 ^ (n - 1)) = 1 := by
  obtain ⟨h, hh⟩ := x_mul_inl_pow_two_pow n hn c (by omega : 1 ≤ n - 1)
  have hx1 : (x n hn) ^ (2 ^ (n - 1)) = 1 := by
    conv_lhs => arg 2; rw [← orderOf_x n hn]
    exact pow_orderOf_eq_one (x n hn)
  have hc1 : (SemidirectProduct.inl c : NicoteraTwoGroup n hn) ^ (2 ^ (n - 1 + 1) * h) = 1 := by
    rw [show n - 1 + 1 = n by omega, pow_mul, inl_pow_two_pow_eq_one n hn, one_pow]
  rw [hh, hx1, hc1, mul_one]

/-- Every element of the form $x \cdot \mathrm{inl}(c)$ has exact order $2^{n - 1}$. -/
theorem orderOf_x_mul_inl (n : ℕ) (hn : 2 ≤ n)
    (c : Multiplicative (ZMod (2 ^ n) × ZMod (2 ^ n))) :
    orderOf (x n hn * SemidirectProduct.inl c) = 2 ^ (n - 1) := by
  have hdvd1 : orderOf (x n hn * SemidirectProduct.inl c) ∣ 2 ^ (n - 1) :=
    orderOf_dvd_of_pow_eq_one (x_mul_inl_pow_two_pow_sub_one n hn c)
  have hdvd2 : 2 ^ (n - 1) ∣ orderOf (x n hn * SemidirectProduct.inl c) := by
    have hmap :
        orderOf (SemidirectProduct.rightHom (x n hn * SemidirectProduct.inl c)) ∣
          orderOf (x n hn * SemidirectProduct.inl c) :=
      orderOf_map_dvd SemidirectProduct.rightHom (x n hn * SemidirectProduct.inl c)
    have hr :
        SemidirectProduct.rightHom (x n hn * SemidirectProduct.inl c) =
          Multiplicative.ofAdd (1 : ZMod (2 ^ (n - 1))) := by
      simp [x_def]
    have hord : orderOf (Multiplicative.ofAdd (1 : ZMod (2 ^ (n - 1)))) = 2 ^ (n - 1) := by
      have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero (n - 1) (by decide)⟩
      change addOrderOf (1 : ZMod (2 ^ (n - 1))) = 2 ^ (n - 1)
      exact ZMod.addOrderOf_one (2 ^ (n - 1))
    rwa [hr, hord] at hmap
  exact Nat.dvd_antisymm hdvd1 hdvd2

end NicoteraTwoGroup

private lemma conj_x_mul_inl_pow (n : ℕ) (hn : 2 ≤ n)
    (d y : Multiplicative (ZMod (2 ^ n) × ZMod (2 ^ n))) (k : ℕ) :
    (NicoteraTwoGroup.x n hn * SemidirectProduct.inl d) ^ k * SemidirectProduct.inl y *
        ((NicoteraTwoGroup.x n hn * SemidirectProduct.inl d) ^ k)⁻¹ =
      (NicoteraTwoGroup.x n hn) ^ k * SemidirectProduct.inl y *
        ((NicoteraTwoGroup.x n hn) ^ k)⁻¹ := by
  have hstep : ∀ z : Multiplicative (ZMod (2 ^ n) × ZMod (2 ^ n)),
      (NicoteraTwoGroup.x n hn * SemidirectProduct.inl d) * SemidirectProduct.inl z *
          (NicoteraTwoGroup.x n hn * SemidirectProduct.inl d)⁻¹ =
        NicoteraTwoGroup.x n hn * SemidirectProduct.inl z * (NicoteraTwoGroup.x n hn)⁻¹ := by
    intro z
    have hcomm :
        SemidirectProduct.inl (φ := nicoteraTwoAction n hn) d * SemidirectProduct.inl z *
            (SemidirectProduct.inl (φ := nicoteraTwoAction n hn) d)⁻¹ =
          SemidirectProduct.inl z := by
      rw [← map_inv, ← map_mul, ← map_mul, mul_comm d z, mul_assoc, mul_inv_cancel, mul_one]
    calc (NicoteraTwoGroup.x n hn * SemidirectProduct.inl d) * SemidirectProduct.inl z *
            (NicoteraTwoGroup.x n hn * SemidirectProduct.inl d)⁻¹
        = NicoteraTwoGroup.x n hn *
            (SemidirectProduct.inl d * SemidirectProduct.inl z *
              (SemidirectProduct.inl d)⁻¹) * (NicoteraTwoGroup.x n hn)⁻¹ := by
          rw [mul_inv_rev]; group
      _ = NicoteraTwoGroup.x n hn * SemidirectProduct.inl z *
            (NicoteraTwoGroup.x n hn)⁻¹ := by rw [hcomm]
  induction k with
  | zero => simp
  | succ k ih =>
    have hpow_inl :
        (NicoteraTwoGroup.x n hn) ^ k * SemidirectProduct.inl y *
            ((NicoteraTwoGroup.x n hn) ^ k)⁻¹ =
          SemidirectProduct.inl
            (nicoteraTwoAction n hn ((Multiplicative.ofAdd 1) ^ k) y) := by
      rw [NicoteraTwoGroup.x_def, ← SemidirectProduct.inr.map_pow,
        ← SemidirectProduct.inr.map_inv, SemidirectProduct.inl_aut]
    calc (NicoteraTwoGroup.x n hn * SemidirectProduct.inl d) ^ (k + 1) *
            SemidirectProduct.inl y *
            ((NicoteraTwoGroup.x n hn * SemidirectProduct.inl d) ^ (k + 1))⁻¹
        = (NicoteraTwoGroup.x n hn * SemidirectProduct.inl d) *
            ((NicoteraTwoGroup.x n hn * SemidirectProduct.inl d) ^ k * SemidirectProduct.inl y *
              ((NicoteraTwoGroup.x n hn * SemidirectProduct.inl d) ^ k)⁻¹) *
            (NicoteraTwoGroup.x n hn * SemidirectProduct.inl d)⁻¹ := by
          rw [pow_succ', mul_inv_rev]; group
      _ = (NicoteraTwoGroup.x n hn * SemidirectProduct.inl d) *
            ((NicoteraTwoGroup.x n hn) ^ k * SemidirectProduct.inl y *
              ((NicoteraTwoGroup.x n hn) ^ k)⁻¹) *
            (NicoteraTwoGroup.x n hn * SemidirectProduct.inl d)⁻¹ := by rw [ih]
      _ = (NicoteraTwoGroup.x n hn * SemidirectProduct.inl d) *
            SemidirectProduct.inl (nicoteraTwoAction n hn ((Multiplicative.ofAdd 1) ^ k) y) *
            (NicoteraTwoGroup.x n hn * SemidirectProduct.inl d)⁻¹ := by rw [hpow_inl]
      _ = NicoteraTwoGroup.x n hn *
            SemidirectProduct.inl (nicoteraTwoAction n hn ((Multiplicative.ofAdd 1) ^ k) y) *
            (NicoteraTwoGroup.x n hn)⁻¹ := hstep _
      _ = NicoteraTwoGroup.x n hn *
            ((NicoteraTwoGroup.x n hn) ^ k * SemidirectProduct.inl y *
              ((NicoteraTwoGroup.x n hn) ^ k)⁻¹) *
            (NicoteraTwoGroup.x n hn)⁻¹ := by rw [← hpow_inl]
      _ = (NicoteraTwoGroup.x n hn) ^ (k + 1) * SemidirectProduct.inl y *
            ((NicoteraTwoGroup.x n hn) ^ (k + 1))⁻¹ := by
          rw [pow_succ', mul_inv_rev]; group

private lemma nicoteraTwoAut_lift_cond (n : ℕ) (hn : 2 ≤ n)
    (d : Multiplicative (ZMod (2 ^ n) × ZMod (2 ^ n)))
    (hd : (NicoteraTwoGroup.x n hn * SemidirectProduct.inl d) ^ (2 ^ (n - 1)) = 1)
    (g : Multiplicative (ZMod (2 ^ (n - 1)))) :
    SemidirectProduct.inl.comp (nicoteraTwoAction n hn g).toMonoidHom =
      (MulAut.conj
          (zmodHomOfPowEqOne (NicoteraTwoGroup.x n hn * SemidirectProduct.inl d) hd g)
        ).toMonoidHom.comp SemidirectProduct.inl := by
  refine DFunLike.ext _ _ fun y ↦ ?_
  let k : ℕ := ZMod.val (Multiplicative.toAdd g)
  have hg : g = (Multiplicative.ofAdd (1 : ZMod (2 ^ (n - 1)))) ^ k := by
    apply Multiplicative.toAdd.injective
    simp [k, nsmul_eq_mul]
  have h1 :
      zmodHomOfPowEqOne (NicoteraTwoGroup.x n hn * SemidirectProduct.inl d) hd g =
        (NicoteraTwoGroup.x n hn * SemidirectProduct.inl d) ^ k := by
    conv_lhs => rw [hg, map_pow, zmodHomOfPowEqOne_ofAdd_one]
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, h1]
  rw [conj_x_mul_inl_pow, NicoteraTwoGroup.x_def, ← SemidirectProduct.inr.map_pow,
    ← SemidirectProduct.inr.map_inv, SemidirectProduct.inl_aut, ← hg]

private def nicoteraTwoAutHom (n : ℕ) (hn : 2 ≤ n)
    (d : Multiplicative (ZMod (2 ^ n) × ZMod (2 ^ n))) :
    NicoteraTwoGroup n hn →* NicoteraTwoGroup n hn :=
  SemidirectProduct.lift SemidirectProduct.inl
    (zmodHomOfPowEqOne (NicoteraTwoGroup.x n hn * SemidirectProduct.inl d)
      (NicoteraTwoGroup.x_mul_inl_pow_two_pow_sub_one n hn d))
    (nicoteraTwoAut_lift_cond n hn d (NicoteraTwoGroup.x_mul_inl_pow_two_pow_sub_one n hn d))

private lemma nicoteraTwoAutHom_inr_one (n : ℕ) (hn : 2 ≤ n)
    (d : Multiplicative (ZMod (2 ^ n) × ZMod (2 ^ n))) :
    nicoteraTwoAutHom n hn d (NicoteraTwoGroup.x n hn) =
      NicoteraTwoGroup.x n hn * SemidirectProduct.inl d := by
  rw [NicoteraTwoGroup.x_def, nicoteraTwoAutHom, SemidirectProduct.lift_inr,
    zmodHomOfPowEqOne_ofAdd_one, ← NicoteraTwoGroup.x_def]

private lemma nicoteraTwoAutHom_comp (n : ℕ) (hn : 2 ≤ n)
    (d : Multiplicative (ZMod (2 ^ n) × ZMod (2 ^ n))) :
    (nicoteraTwoAutHom n hn d⁻¹).comp (nicoteraTwoAutHom n hn d) =
      MonoidHom.id (NicoteraTwoGroup n hn) := by
  refine SemidirectProduct.hom_ext ?_ ?_
  · ext c <;> simp [nicoteraTwoAutHom]
  · refine DFunLike.ext _ _ fun g ↦ ?_
    let k : ℕ := ZMod.val (Multiplicative.toAdd g)
    have hg : g = (Multiplicative.ofAdd (1 : ZMod (2 ^ (n - 1)))) ^ k := by
      apply Multiplicative.toAdd.injective
      simp [k, nsmul_eq_mul]
    rw [hg]
    simp only [MonoidHom.comp_apply, MonoidHom.id_apply, map_pow]
    congr 1
    rw [← NicoteraTwoGroup.x_def, nicoteraTwoAutHom_inr_one, map_mul, nicoteraTwoAutHom_inr_one]
    have hinl : nicoteraTwoAutHom n hn d⁻¹ (SemidirectProduct.inl d) = SemidirectProduct.inl d :=
      SemidirectProduct.lift_inl _ _ _ d
    rw [hinl, map_inv, mul_assoc, inv_mul_cancel, mul_one]

/-- Automorphism $\varphi \in \mathrm{Aut}(G_2(n))$ fixing the base subgroup pointwise and
sending $x \mapsto x c_0$ (`main.tex:215`). -/
def nicoteraTwoAut (n : ℕ) (hn : 2 ≤ n) : MulAut (NicoteraTwoGroup n hn) :=
  let u0 : Multiplicative (ZMod (2 ^ n) × ZMod (2 ^ n)) :=
    Multiplicative.ofAdd ((1 : ZMod (2 ^ n)), 0)
  { toFun := nicoteraTwoAutHom n hn u0
    invFun := nicoteraTwoAutHom n hn u0⁻¹
    left_inv := fun g ↦ DFunLike.congr_fun (nicoteraTwoAutHom_comp n hn u0) g
    right_inv := fun g ↦ DFunLike.congr_fun
      (by simpa only [inv_inv] using nicoteraTwoAutHom_comp n hn u0⁻¹) g
    map_mul' := (nicoteraTwoAutHom n hn u0).map_mul }

/-- `nicoteraTwoAut n hn` fixes every element of the base subgroup pointwise. -/
@[simp, grind =]
theorem nicoteraTwoAut_inl (n : ℕ) (hn : 2 ≤ n)
    (c : Multiplicative (ZMod (2 ^ n) × ZMod (2 ^ n))) :
    nicoteraTwoAut n hn (SemidirectProduct.inl c) = SemidirectProduct.inl c := by
  change nicoteraTwoAutHom n hn _ (SemidirectProduct.inl c) = _
  rw [nicoteraTwoAutHom, SemidirectProduct.lift_inl]

/-- `nicoteraTwoAut n hn` maps $x \mapsto x c_0$. -/
@[simp, grind =]
theorem nicoteraTwoAut_x (n : ℕ) (hn : 2 ≤ n) :
    nicoteraTwoAut n hn (NicoteraTwoGroup.x n hn) =
      NicoteraTwoGroup.x n hn * NicoteraTwoGroup.c₀ n hn := by
  change nicoteraTwoAutHom n hn _ (NicoteraTwoGroup.x n hn) = _
  rw [nicoteraTwoAutHom_inr_one, NicoteraTwoGroup.c₀_def]

/-- The inverse of `nicoteraTwoAut n hn` fixes every element of the base subgroup pointwise. -/
@[simp, grind =]
theorem nicoteraTwoAut_symm_inl (n : ℕ) (hn : 2 ≤ n)
    (c : Multiplicative (ZMod (2 ^ n) × ZMod (2 ^ n))) :
    (nicoteraTwoAut n hn).symm (SemidirectProduct.inl c) = SemidirectProduct.inl c := by
  change nicoteraTwoAutHom n hn _ (SemidirectProduct.inl c) = _
  rw [nicoteraTwoAutHom, SemidirectProduct.lift_inl]

/-- The inverse of `nicoteraTwoAut n hn` maps $x \mapsto x c_0^{-1}$. -/
@[simp, grind =]
theorem nicoteraTwoAut_symm_x (n : ℕ) (hn : 2 ≤ n) :
    (nicoteraTwoAut n hn).symm (NicoteraTwoGroup.x n hn) =
      NicoteraTwoGroup.x n hn * (NicoteraTwoGroup.c₀ n hn)⁻¹ := by
  change nicoteraTwoAutHom n hn _ (NicoteraTwoGroup.x n hn) = _
  rw [nicoteraTwoAutHom_inr_one, NicoteraTwoGroup.c₀_def, map_inv]

private lemma rightHom_nicoteraTwoAut (n : ℕ) (hn : 2 ≤ n) (g : NicoteraTwoGroup n hn) :
    SemidirectProduct.rightHom (nicoteraTwoAut n hn g) = SemidirectProduct.rightHom g := by
  have hcomp :
      SemidirectProduct.rightHom.comp (nicoteraTwoAut n hn).toMonoidHom =
        SemidirectProduct.rightHom := by
    refine SemidirectProduct.hom_ext ?_ ?_
    · refine DFunLike.ext _ _ fun c ↦ ?_
      simp
    · refine DFunLike.ext _ _ fun y ↦ ?_
      let k : ℕ := ZMod.val (Multiplicative.toAdd y)
      have hy : y = (Multiplicative.ofAdd (1 : ZMod (2 ^ (n - 1)))) ^ k := by
        apply Multiplicative.toAdd.injective
        simp [k, nsmul_eq_mul]
      rw [hy]
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, map_pow]
      congr 1
      change SemidirectProduct.rightHom (nicoteraTwoAut n hn (NicoteraTwoGroup.x n hn)) =
        SemidirectProduct.rightHom (NicoteraTwoGroup.x n hn)
      rw [nicoteraTwoAut_x, map_mul, NicoteraTwoGroup.c₀_def, SemidirectProduct.rightHom_inl,
        mul_one]
  exact DFunLike.congr_fun hcomp g

/-- Exact description of $[G_2(n), \varphi] = [\langle x \rangle, \varphi]$ (`main.tex:215-216`). -/
theorem twistedUnitClass_nicoteraTwoAut_eq (n : ℕ) (hn : 2 ≤ n) :
    twistedUnitClass (nicoteraTwoAut n hn).toMonoidHom =
      Set.range fun m : ZMod (2 ^ (n - 1)) ↦
        (NicoteraTwoGroup.x n hn ^ m.val)⁻¹ *
          nicoteraTwoAut n hn (NicoteraTwoGroup.x n hn ^ m.val) := by
  ext y
  rw [mem_twistedUnitClass_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, rfl⟩
    let m : ZMod (2 ^ (n - 1)) := Multiplicative.toAdd g.right
    let u : Multiplicative (ZMod (2 ^ n) × ZMod (2 ^ n)) :=
      (nicoteraTwoAction n hn g.right)⁻¹ g.left
    have hgr : SemidirectProduct.inr (φ := nicoteraTwoAction n hn) g.right =
        NicoteraTwoGroup.x n hn ^ m.val := by
      rw [NicoteraTwoGroup.x_def, ← map_pow]
      congr 1
      apply Multiplicative.toAdd.injective
      simp [m, nsmul_eq_mul]
    have hg : g = NicoteraTwoGroup.x n hn ^ m.val * SemidirectProduct.inl u := by
      have hinl :
          SemidirectProduct.inr (φ := nicoteraTwoAction n hn) g.right *
              SemidirectProduct.inl u =
            SemidirectProduct.inl g.left *
              SemidirectProduct.inr (φ := nicoteraTwoAction n hn) g.right := by
        calc SemidirectProduct.inr g.right * SemidirectProduct.inl u
            = (SemidirectProduct.inr g.right * SemidirectProduct.inl u *
                (SemidirectProduct.inr g.right)⁻¹) * SemidirectProduct.inr g.right := by group
          _ = (SemidirectProduct.inr g.right * SemidirectProduct.inl u *
                SemidirectProduct.inr g.right⁻¹) * SemidirectProduct.inr g.right := by
              rw [SemidirectProduct.inr.map_inv]
          _ = SemidirectProduct.inl (nicoteraTwoAction n hn g.right u) *
                SemidirectProduct.inr g.right := by
              rw [SemidirectProduct.inl_aut]
          _ = SemidirectProduct.inl g.left * SemidirectProduct.inr g.right := by simp [u]
      rw [← hgr, hinl, SemidirectProduct.inl_left_mul_inr_right]
    let z : NicoteraTwoGroup n hn :=
      (NicoteraTwoGroup.x n hn ^ m.val)⁻¹ *
        nicoteraTwoAut n hn (NicoteraTwoGroup.x n hn ^ m.val)
    have hz_right : z.right = 1 := by
      change SemidirectProduct.rightHom z = 1
      dsimp only [z]
      rw [map_mul, map_inv, rightHom_nicoteraTwoAut, inv_mul_cancel]
    have hz_inl : z = SemidirectProduct.inl z.left := SemidirectProduct.ext rfl hz_right
    have hcomm : z * SemidirectProduct.inl u = SemidirectProduct.inl u * z := by
      rw [hz_inl, ← map_mul, ← map_mul, mul_comm z.left u]
    refine ⟨m, ?_⟩
    symm
    calc g⁻¹ * (nicoteraTwoAut n hn).toMonoidHom g
        = (SemidirectProduct.inl u)⁻¹ * z * SemidirectProduct.inl u := by
          rw [hg, map_mul]
          change (NicoteraTwoGroup.x n hn ^ m.val * SemidirectProduct.inl u)⁻¹ *
              (nicoteraTwoAut n hn (NicoteraTwoGroup.x n hn ^ m.val) *
                nicoteraTwoAut n hn (SemidirectProduct.inl u)) = _
          rw [nicoteraTwoAut_inl]
          dsimp only [z]
          group
      _ = (SemidirectProduct.inl u)⁻¹ * (SemidirectProduct.inl u * z) := by
          rw [mul_assoc, hcomm, ← mul_assoc]
      _ = z := by group
  · rintro ⟨m, rfl⟩
    exact ⟨NicoteraTwoGroup.x n hn ^ m.val, rfl⟩

/-- Inclusion $[G_2(n), \varphi] \subseteq [\langle x \rangle, \varphi]$ (`main.tex:215-216`). -/
theorem twistedUnitClass_nicoteraTwoAut_subset (n : ℕ) (hn : 2 ≤ n) :
    twistedUnitClass (nicoteraTwoAut n hn).toMonoidHom ⊆
      Set.range fun m : ZMod (2 ^ (n - 1)) ↦
        (NicoteraTwoGroup.x n hn ^ m.val)⁻¹ *
          nicoteraTwoAut n hn (NicoteraTwoGroup.x n hn ^ m.val) :=
  (twistedUnitClass_nicoteraTwoAut_eq n hn).subset

/-- Cardinality bound $|[G_2(n), \varphi]| \le 2^{n - 1}$ (`main.tex:217`). -/
theorem natCard_twistedUnitClass_nicoteraTwoAut_le (n : ℕ) (hn : 2 ≤ n) :
    Nat.card ↥(twistedUnitClass (nicoteraTwoAut n hn).toMonoidHom) ≤ 2 ^ (n - 1) := by
  have : NeZero (2 ^ (n - 1)) := ⟨pow_ne_zero (n - 1) (by decide)⟩
  let f : ZMod (2 ^ (n - 1)) → NicoteraTwoGroup n hn :=
    fun m ↦ (NicoteraTwoGroup.x n hn ^ m.val)⁻¹ *
      nicoteraTwoAut n hn (NicoteraTwoGroup.x n hn ^ m.val)
  have hle :
      Nat.card ↥(twistedUnitClass (nicoteraTwoAut n hn).toMonoidHom) ≤
        Nat.card (Set.range f) :=
    Nat.card_mono (Set.toFinite _) (twistedUnitClass_nicoteraTwoAut_subset n hn)
  have hrange : Nat.card (Set.range f) ≤ Nat.card (ZMod (2 ^ (n - 1))) :=
    Nat.card_le_card_of_surjective (Set.rangeFactorization f) Set.rangeFactorization_surjective
  simpa [Nat.card_zmod] using hle.trans hrange

/-- The element $c_0 = x^{-1} x^\varphi$ belongs to $[G_2(n), \varphi]$ (`main.tex:217`). -/
theorem c₀_mem_twistedUnitClass_nicoteraTwoAut (n : ℕ) (hn : 2 ≤ n) :
    NicoteraTwoGroup.c₀ n hn ∈ twistedUnitClass (nicoteraTwoAut n hn).toMonoidHom := by
  rw [mem_twistedUnitClass_iff]
  refine ⟨NicoteraTwoGroup.x n hn, ?_⟩
  simp

/-- For every $n \ge 2$, $[G_2(n), \varphi]$ is not a subgroup of $G_2(n)$ (`main.tex:210-217`). -/
theorem not_isTwistedUnitSubgroup_nicoteraTwoAut (n : ℕ) (hn : 2 ≤ n) :
    ¬ IsTwistedUnitSubgroup (nicoteraTwoAut n hn).toMonoidHom := by
  intro hsub
  rw [isTwistedUnitSubgroup_def] at hsub
  obtain ⟨K, hK⟩ := hsub
  have hc₀ : NicoteraTwoGroup.c₀ n hn ∈ K := by
    rw [← SetLike.mem_coe, hK]
    exact c₀_mem_twistedUnitClass_nicoteraTwoAut n hn
  have hle_zpow : Subgroup.zpowers (NicoteraTwoGroup.c₀ n hn) ≤ K :=
    Subgroup.zpowers_le.mpr hc₀
  have hcard_le : Nat.card (Subgroup.zpowers (NicoteraTwoGroup.c₀ n hn)) ≤ Nat.card K :=
    Subgroup.card_le_of_le hle_zpow
  have hcardK :
      Nat.card K = Nat.card ↥(twistedUnitClass (nicoteraTwoAut n hn).toMonoidHom) := by
    rw [← hK]
    rfl
  rw [Nat.card_zpowers, NicoteraTwoGroup.orderOf_c₀ n hn, hcardK] at hcard_le
  have hbound := hcard_le.trans (natCard_twistedUnitClass_nicoteraTwoAut_le n hn)
  have hlt : 2 ^ (n - 1) < 2 ^ n := Nat.pow_lt_pow_right (by decide) (by omega)
  omega

/-- For every $n \ge 2$, `NicoteraTwoGroup n hn` does not have the twisted-unit subgroup
property (`main.tex:210-217`). -/
theorem not_hasTwistedUnitSubgroupProperty_nicoteraTwoGroup (n : ℕ) (hn : 2 ≤ n) :
    ¬ HasTwistedUnitSubgroupProperty (NicoteraTwoGroup n hn) := by
  intro h
  rw [hasTwistedUnitSubgroupProperty_iff] at h
  exact not_isTwistedUnitSubgroup_nicoteraTwoAut n hn (h (nicoteraTwoAut n hn))

/-! ### 3. Dihedral $2$-Groups $D_{2^n}$ ($n > 2$) and $D_8$ (`main.tex:220-223`) -/

/-- Automorphism of `DihedralGroup m` fixing rotations pointwise (`r i ↦ r i`) and shifting
reflections (`sr i ↦ sr (i - 1)`), corresponding to $a \mapsto a$ and $x \mapsto x a^{-1}$
(`main.tex:220-221`). -/
def dihedralTwoPowAut (m : ℕ) : MulAut (DihedralGroup m) where
  toFun
    | DihedralGroup.r i => DihedralGroup.r i
    | DihedralGroup.sr i => DihedralGroup.sr (i - 1)
  invFun
    | DihedralGroup.r i => DihedralGroup.r i
    | DihedralGroup.sr i => DihedralGroup.sr (i + 1)
  left_inv
    | DihedralGroup.r _ => rfl
    | DihedralGroup.sr i => by simp
  right_inv
    | DihedralGroup.r _ => rfl
    | DihedralGroup.sr i => by simp
  map_mul' := by
    rintro (i | i) (j | j) <;> simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- Evaluation of `dihedralTwoPowAut` on a rotation `DihedralGroup.r i`. -/
@[simp, grind =]
theorem dihedralTwoPowAut_r (m : ℕ) (i : ZMod m) :
    dihedralTwoPowAut m (DihedralGroup.r i) = DihedralGroup.r i := by rfl

/-- Evaluation of `dihedralTwoPowAut` on a reflection `DihedralGroup.sr i`. -/
@[simp, grind =]
theorem dihedralTwoPowAut_sr (m : ℕ) (i : ZMod m) :
    dihedralTwoPowAut m (DihedralGroup.sr i) = DihedralGroup.sr (i - 1) := by rfl

/-- Evaluation of `(dihedralTwoPowAut m).symm` on a rotation `DihedralGroup.r i`. -/
@[simp, grind =]
theorem dihedralTwoPowAut_symm_r (m : ℕ) (i : ZMod m) :
    (dihedralTwoPowAut m).symm (DihedralGroup.r i) = DihedralGroup.r i := by rfl

/-- Evaluation of `(dihedralTwoPowAut m).symm` on a reflection `DihedralGroup.sr i`. -/
@[simp, grind =]
theorem dihedralTwoPowAut_symm_sr (m : ℕ) (i : ZMod m) :
    (dihedralTwoPowAut m).symm (DihedralGroup.sr i) = DihedralGroup.sr (i + 1) := by rfl

/-- Exact twisted-unit class `[DihedralGroup m, dihedralTwoPowAut m] = {1, r (-1)}`
(`main.tex:221`). -/
theorem twistedUnitClass_dihedralTwoPowAut (m : ℕ) :
    twistedUnitClass (dihedralTwoPowAut m).toMonoidHom = {1, DihedralGroup.r (-1)} := by
  ext y
  rw [mem_twistedUnitClass_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i | i, rfl⟩
    · left
      simp
    · right
      simp
  · rintro (rfl | rfl)
    · exact ⟨DihedralGroup.r 0, by simp⟩
    · exact ⟨DihedralGroup.sr 0, by simp⟩

/-- Cardinality bound $|[D_{2m}, \varphi]| \le 2$ (`main.tex:221`). -/
theorem natCard_twistedUnitClass_dihedralTwoPowAut_le (m : ℕ) :
    Nat.card ↥(twistedUnitClass (dihedralTwoPowAut m).toMonoidHom) ≤ 2 := by
  rw [twistedUnitClass_dihedralTwoPowAut]
  let f : Fin 2 → ↥({(1 : DihedralGroup m), DihedralGroup.r (-1)} : Set (DihedralGroup m)) :=
    fun k ↦ if k = 0 then ⟨1, by simp⟩ else ⟨DihedralGroup.r (-1), by simp⟩
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, by simp [f]⟩
  simpa [Nat.card_fin] using Nat.card_le_card_of_surjective f hsurj

/-- For every $m \ge 3$ (in particular $m \ge 4$), `[DihedralGroup m, dihedralTwoPowAut m]` is
not a subgroup of `DihedralGroup m` (`main.tex:220-221`). -/
theorem not_isTwistedUnitSubgroup_dihedralTwoPowAut_of_three_le {m : ℕ} (hm : 3 ≤ m) :
    ¬ IsTwistedUnitSubgroup (dihedralTwoPowAut m).toMonoidHom := by
  intro hsub
  rw [isTwistedUnitSubgroup_def] at hsub
  obtain ⟨K, hK⟩ := hsub
  have ha : DihedralGroup.r (-1 : ZMod m) ∈ K := by
    rw [← SetLike.mem_coe, hK, twistedUnitClass_dihedralTwoPowAut]
    simp
  have hsq : DihedralGroup.r (-1 : ZMod m) * DihedralGroup.r (-1 : ZMod m) ∈ K := K.mul_mem ha ha
  rw [← SetLike.mem_coe, hK, twistedUnitClass_dihedralTwoPowAut, DihedralGroup.r_mul_r,
    Set.mem_insert_iff, Set.mem_singleton_iff, DihedralGroup.one_def, DihedralGroup.r.injEq,
    DihedralGroup.r.injEq] at hsq
  rcases hsq with h0 | h1
  · have h2 : (2 : ZMod m) = 0 := by
      have : -(-1 + -1 : ZMod m) = -0 := congrArg Neg.neg h0
      simpa [one_add_one_eq_two] using this
    have hdvd : m ∣ 2 := (ZMod.natCast_eq_zero_iff 2 m).mp h2
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  · have h1' : (1 : ZMod m) = 0 := by
      have : -(-1 + -1 : ZMod m) + (-1) = -(-1) + (-1) := congrArg (fun t ↦ -t + (-1)) h1
      simpa using this
    have hdvd : m ∣ 1 := (ZMod.natCast_eq_zero_iff 1 m).mp (by simpa using h1')
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega

/-- For every $n \ge 3$, `[DihedralGroup (2 ^ (n - 1)), dihedralTwoPowAut (2 ^ (n - 1))]` is not
a subgroup of $D_{2^n} = \mathrm{DihedralGroup}(2^{n - 1})$ (`main.tex:220-221`). -/
theorem not_isTwistedUnitSubgroup_dihedralTwoPowAut (n : ℕ) (hn : 3 ≤ n) :
    ¬ IsTwistedUnitSubgroup (dihedralTwoPowAut (2 ^ (n - 1))).toMonoidHom :=
  not_isTwistedUnitSubgroup_dihedralTwoPowAut_of_three_le
    (by
      have h4 : 4 ≤ 2 ^ (n - 1) := by
        calc 4 = 2 ^ 2 := by decide
          _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by decide) (by omega)
      omega)

/-- For every $n \ge 3$, $D_{2^n} = \mathrm{DihedralGroup}(2^{n - 1})$ fails the twisted-unit
subgroup property (`main.tex:220-221`). -/
theorem not_hasTwistedUnitSubgroupProperty_dihedralTwoPow (n : ℕ) (hn : 3 ≤ n) :
    ¬ HasTwistedUnitSubgroupProperty (DihedralGroup (2 ^ (n - 1))) := by
  intro h
  rw [hasTwistedUnitSubgroupProperty_iff] at h
  exact not_isTwistedUnitSubgroup_dihedralTwoPowAut n hn
    (h (dihedralTwoPowAut (2 ^ (n - 1))))

/-- Center-fixing witness automorphism of $D_8 = \mathrm{DihedralGroup}\, 4$ (`main.tex:223`). -/
def dihedralFourAut : MulAut (DihedralGroup 4) :=
  dihedralTwoPowAut 4

/-- Definitional unfolding of `dihedralFourAut`. -/
theorem dihedralFourAut_def : dihedralFourAut = dihedralTwoPowAut 4 := by rfl

/-- `dihedralFourAut` restricts to the identity on the center $Z(D_8)$ (`main.tex:223`). -/
theorem dihedralFourAut_eqOn_center :
    ∀ z ∈ Subgroup.center (DihedralGroup 4), dihedralFourAut z = z := by
  intro z hz
  rw [Subgroup.mem_center_iff] at hz
  rcases z with i | i
  · rfl
  · exfalso
    have hcomm := hz (DihedralGroup.r 1)
    rw [DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr.injEq] at hcomm
    have h2 : (2 : ZMod 4) = 0 := by
      have : (i + 1 : ZMod 4) - (i - 1) = 0 := sub_eq_zero.mpr hcomm.symm
      ring_nf at this
      exact this
    exact absurd h2 (by decide)

/-- `[D_8, dihedralFourAut]` is not a subgroup of $D_8$ (`main.tex:223`). -/
theorem not_isTwistedUnitSubgroup_dihedralFourAut :
    ¬ IsTwistedUnitSubgroup dihedralFourAut.toMonoidHom :=
  not_isTwistedUnitSubgroup_dihedralTwoPowAut_of_three_le (m := 4) (by decide)

/-- `DihedralGroup 4` does not have the twisted-unit subgroup property. -/
theorem not_hasTwistedUnitSubgroupProperty_dihedralFour :
    ¬ HasTwistedUnitSubgroupProperty (DihedralGroup 4) := by
  intro h
  rw [hasTwistedUnitSubgroupProperty_iff] at h
  exact not_isTwistedUnitSubgroup_dihedralFourAut (h dihedralFourAut)

/-! ### 4. The Quaternion Group $Q_8 = \mathrm{QuaternionGroup}\, 2$ (`main.tex:223-224`) -/

/-- Center-fixing automorphism of $Q_8 = \mathrm{QuaternionGroup}\, 2$ sending
`a i ↦ a i` and `xa i ↦ xa (i - 1)`, corresponding to $i \mapsto i$ and $j \mapsto k$ since
$i \cdot j = \mathrm{a}\, 1 \cdot \mathrm{xa}\, 0 = \mathrm{xa}(-1) = \mathrm{xa}\, 3$
(`main.tex:223-224`). -/
def quaternionTwoAut : MulAut (QuaternionGroup 2) where
  toFun
    | QuaternionGroup.a i => QuaternionGroup.a i
    | QuaternionGroup.xa i => QuaternionGroup.xa (i - 1)
  invFun
    | QuaternionGroup.a i => QuaternionGroup.a i
    | QuaternionGroup.xa i => QuaternionGroup.xa (i + 1)
  left_inv
    | QuaternionGroup.a _ => rfl
    | QuaternionGroup.xa i => by simp
  right_inv
    | QuaternionGroup.a _ => rfl
    | QuaternionGroup.xa i => by simp
  map_mul' := by
    rintro (i | i) (j | j) <;> simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]

/-- Evaluation of `quaternionTwoAut` on `QuaternionGroup.a i`. -/
@[simp, grind =]
theorem quaternionTwoAut_a (i : ZMod (2 * 2)) :
    quaternionTwoAut (QuaternionGroup.a i) = QuaternionGroup.a i := by rfl

/-- Evaluation of `quaternionTwoAut` on `QuaternionGroup.xa i`. -/
@[simp, grind =]
theorem quaternionTwoAut_xa (i : ZMod (2 * 2)) :
    quaternionTwoAut (QuaternionGroup.xa i) = QuaternionGroup.xa (i - 1) := by rfl

/-- Evaluation of `quaternionTwoAut.symm` on `QuaternionGroup.a i`. -/
@[simp, grind =]
theorem quaternionTwoAut_symm_a (i : ZMod (2 * 2)) :
    quaternionTwoAut.symm (QuaternionGroup.a i) = QuaternionGroup.a i := by rfl

/-- Evaluation of `quaternionTwoAut.symm` on `QuaternionGroup.xa i`. -/
@[simp, grind =]
theorem quaternionTwoAut_symm_xa (i : ZMod (2 * 2)) :
    quaternionTwoAut.symm (QuaternionGroup.xa i) = QuaternionGroup.xa (i + 1) := by rfl

/-- `quaternionTwoAut` maps `j = xa 0` to `k = i * j = a 1 * xa 0` (`main.tex:224`). -/
theorem quaternionTwoAut_xa_zero :
    quaternionTwoAut (QuaternionGroup.xa 0) = QuaternionGroup.a 1 * QuaternionGroup.xa 0 := by
  simp

/-- `quaternionTwoAut` restricts to the identity on the center $Z(Q_8)$ (`main.tex:223-224`). -/
theorem quaternionTwoAut_eqOn_center :
    ∀ z ∈ Subgroup.center (QuaternionGroup 2), quaternionTwoAut z = z := by
  intro z hz
  rw [QuaternionGroup.center_eq_zpowers_a (by decide : 2 ≤ 2), Subgroup.mem_zpowers_iff] at hz
  obtain ⟨k, rfl⟩ := hz
  rw [map_zpow, quaternionTwoAut_a]

private lemma inv_xa_two (i : ZMod (2 * 2)) :
    (QuaternionGroup.xa i : QuaternionGroup 2)⁻¹ = QuaternionGroup.xa (2 + i) := by
  refine inv_eq_of_mul_eq_one_right ?_
  rw [QuaternionGroup.xa_mul_xa, show ((2 : ℕ) : ZMod (2 * 2)) + (2 + i) - i = 4 by ring,
    show (4 : ZMod (2 * 2)) = 0 from rfl, QuaternionGroup.a_zero]

/-- Exact twisted-unit class `[Q_8, quaternionTwoAut] = {1, a 3}` (`{1, -i}` in
`main.tex:224`). -/
theorem twistedUnitClass_quaternionTwoAut :
    twistedUnitClass quaternionTwoAut.toMonoidHom = {1, QuaternionGroup.a 3} := by
  ext y
  rw [mem_twistedUnitClass_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨i | i, rfl⟩
    · left
      simp
    · right
      change (QuaternionGroup.xa i : QuaternionGroup 2)⁻¹ *
          quaternionTwoAut (QuaternionGroup.xa i) = QuaternionGroup.a 3
      rw [inv_xa_two, quaternionTwoAut_xa, QuaternionGroup.xa_mul_xa, QuaternionGroup.a.injEq]
      calc ((2 : ℕ) : ZMod (2 * 2)) + (i - 1) - (2 + i) = (-1 : ZMod 4) := by ring
        _ = (3 : ZMod 4) := by decide
  · rintro (rfl | rfl)
    · exact ⟨QuaternionGroup.a 0, by simp⟩
    · exact ⟨QuaternionGroup.xa 0, by
        change (QuaternionGroup.xa 0 : QuaternionGroup 2)⁻¹ *
            quaternionTwoAut (QuaternionGroup.xa 0) = QuaternionGroup.a 3
        rw [inv_xa_two, quaternionTwoAut_xa, QuaternionGroup.xa_mul_xa, QuaternionGroup.a.injEq]
        decide⟩

/-- `[Q_8, quaternionTwoAut] = {1, -i}` is not a subgroup of $Q_8$ (`main.tex:223-224`). -/
theorem not_isTwistedUnitSubgroup_quaternionTwoAut :
    ¬ IsTwistedUnitSubgroup quaternionTwoAut.toMonoidHom := by
  intro hsub
  rw [isTwistedUnitSubgroup_def] at hsub
  obtain ⟨K, hK⟩ := hsub
  have ha3 : QuaternionGroup.a (3 : ZMod 4) ∈ K := by
    rw [← SetLike.mem_coe, hK, twistedUnitClass_quaternionTwoAut]
    simp
  have hsq : QuaternionGroup.a (3 : ZMod 4) * QuaternionGroup.a (3 : ZMod 4) ∈ K :=
    K.mul_mem ha3 ha3
  rw [← SetLike.mem_coe, hK, twistedUnitClass_quaternionTwoAut, QuaternionGroup.a_mul_a,
    Set.mem_insert_iff, Set.mem_singleton_iff, QuaternionGroup.one_def,
    QuaternionGroup.a.injEq, QuaternionGroup.a.injEq] at hsq
  revert hsq
  decide

/-- `QuaternionGroup 2` does not have the twisted-unit subgroup property (`main.tex:223-224`). -/
theorem not_hasTwistedUnitSubgroupProperty_quaternionTwo :
    ¬ HasTwistedUnitSubgroupProperty (QuaternionGroup 2) := by
  intro h
  rw [hasTwistedUnitSubgroupProperty_iff] at h
  exact not_isTwistedUnitSubgroup_quaternionTwoAut (h quaternionTwoAut)

end Papers.arxiv_2405_08433
