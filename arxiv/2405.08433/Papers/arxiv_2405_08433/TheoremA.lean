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

public import Papers.arxiv_2405_08433.Basic
public import Papers.arxiv_2405_08433.OddPGroupDef
public import Mathlib.Data.Nat.Nth
public import Mathlib.Topology.Algebra.RestrictedProduct.Basic
public import TauCeti.Topology.Algebra.RestrictedProduct.Basic

import Mathlib.Tactic

/-!
# Theorem A and the Infinite Non-Nilpotent Group with Subgroup Twisted Unit Classes

This module formalizes the proof of Theorem A (`main.tex`,
Section 2, lines 128–181), the Problem 3 counterexamples (`line 204`), and the Corollary
constructing an infinite non-nilpotent group in which `[G, φ] ≤ G` for every `φ ∈ Aut G`
(`lines 187–202`) from Chiara Nicotera, *"On finite groups in which the twisted conjugacy classes
of the unit element are subgroups"* (`arXiv:2405.08433`), strictly under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Twisted unit classes of `NicoteraGroup p n hp2 hn`**:
  `NicoteraGroup.inv_mul_mem_baseSubgroup_of_mem`, `NicoteraGroup.inv_mul_x_mem_baseSubgroup`,
  `NicoteraGroup.twistedUnitClass_x_zpow_eq_zpowers`,
  `NicoteraGroup.hasTwistedUnitSubgroupProperty`.
- **Theorem A and Problem 3 witnesses**:
  `hasTwistedUnitSubgroupProperty_punit`, `isPGroup_punit`, `nilpotencyClass_punit`,
  `nilpotencyClass_multiplicative_zmod_prime`, `isPGroup_multiplicative_zmod`,
  `hasTwistedUnitSubgroupProperty_multiplicative_zmod_prime`, `theorem_A_odd_prime`,
  `theorem_A`, `nicoteraGroup_two_problem3_witness`.
- **Corollary (infinite non-nilpotent group)**:
  `nthOddPrime`, `nthOddPrime_def`, `nthOddPrime_prime`, `nthOddPrime_ne_two`,
  `nthOddPrime_strictMono`, `nthOddPrime_ne`, `NicoteraCoordGroup`, `NicoteraInfiniteGroup`,
  `NicoteraInfiniteGroup.factorIncl`, `NicoteraInfiniteGroup.factorSubgroup`,
  `NicoteraInfiniteGroup.restrictAut`, `infinite_nicoteraInfiniteGroup`,
  `not_isNilpotent_nicoteraInfiniteGroup`, `twistedUnitClass_nicoteraInfiniteGroup_eq_iSup`,
  `hasTwistedUnitSubgroupProperty_nicoteraInfiniteGroup`, `corollary_infinite_nonNilpotent`.

## Source correspondence

- `main.tex` (Section 2, lines 128–181 & Section 3, lines 185–204):
  - Step `(*)` (`lines 147–159`): `NicoteraGroup.inv_mul_mem_baseSubgroup_of_mem`.
  - Action on `x` (`lines 161–164`): `NicoteraGroup.inv_mul_x_mem_baseSubgroup`.
  - Equality `V = ⟨[x, φ]⟩` (`lines 166–173`): `NicoteraGroup.twistedUnitClass_x_zpow_eq_zpowers`.
  - Proof `[G, φ] = B⟨[x, φ]⟩ ≤ G` (`lines 175–181`):
    `NicoteraGroup.hasTwistedUnitSubgroupProperty`.
  - Theorem A and `n = 2` Problem 3 counterexample (`lines 128–130, 185, 204`):
    `theorem_A_odd_prime`, `theorem_A`, `nicoteraGroup_two_problem3_witness`.
  - Corollary (`lines 187–202`): `NicoteraInfiniteGroup`, `infinite_nicoteraInfiniteGroup`,
    `not_isNilpotent_nicoteraInfiniteGroup`, `twistedUnitClass_nicoteraInfiniteGroup_eq_iSup`,
    `hasTwistedUnitSubgroupProperty_nicoteraInfiniteGroup`, `corollary_infinite_nonNilpotent`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_08433

/-! ### 1. Proof that `[G, φ] ≤ G` for `NicoteraGroup p n hp2 hn` -/

namespace NicoteraGroup

private def swapAut (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    MulAut (NicoteraGroup p n hp2 hn) where
  toFun g := ⟨Multiplicative.ofAdd ((Multiplicative.toAdd g.left).2,
    (Multiplicative.toAdd g.left).1), g.right⟩
  invFun g := ⟨Multiplicative.ofAdd ((Multiplicative.toAdd g.left).2,
    (Multiplicative.toAdd g.left).1), g.right⟩
  left_inv g := by cases g; apply SemidirectProduct.ext <;> simp
  right_inv g := by cases g; apply SemidirectProduct.ext <;> simp
  map_mul' g h := by
    apply SemidirectProduct.ext
    · simp only [SemidirectProduct.mul_left, nicoteraAction_apply, ← ofAdd_add]
      rfl
    · simp

private lemma swapAut_a (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    swapAut p n hp2 hn (a p n hp2 hn) = b p n hp2 hn := by
  apply SemidirectProduct.ext <;> simp [swapAut, a_def, b_def]

private lemma swapAut_b (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    swapAut p n hp2 hn (b p n hp2 hn) = a p n hp2 hn := by
  apply SemidirectProduct.ext <;> simp [swapAut, a_def, b_def]

private lemma swapAut_mem_baseSubgroup_iff {p n : ℕ} [Fact p.Prime] {hp2 : p ≠ 2}
    {hn : 2 ≤ n} (g : NicoteraGroup p n hp2 hn) :
    swapAut p n hp2 hn g ∈ baseSubgroup p n hp2 hn ↔ g ∈ baseSubgroup p n hp2 hn := by
  simp [mem_baseSubgroup_iff, swapAut]

private lemma eq_inl_mul_x_zpow {p n : ℕ} [Fact p.Prime] {hp2 : p ≠ 2} {hn : 2 ≤ n}
    (g : NicoteraGroup p n hp2 hn) :
    g = SemidirectProduct.inl g.left *
      (x p n hp2 hn) ^ (ZMod.cast (Multiplicative.toAdd g.right) : ℤ) := by
  have hgr : (x p n hp2 hn) ^ (ZMod.cast (Multiplicative.toAdd g.right) : ℤ) =
      SemidirectProduct.inr g.right := by
    rw [x_zpow_eq_inr, ZMod.intCast_zmod_cast, ofAdd_toAdd]
  rw [hgr, SemidirectProduct.inl_left_mul_inr_right]

private lemma inl_pow_prime_pow_eq_one {p n : ℕ} [Fact p.Prime] {hp2 : p ≠ 2} {hn : 2 ≤ n}
    (c : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) :
    (SemidirectProduct.inl (φ := nicoteraAction p n hp2 hn) c) ^ (p ^ n) = 1 := by
  rw [← SemidirectProduct.inl.map_pow, ← SemidirectProduct.inl.map_one,
    SemidirectProduct.inl_inj]
  apply Multiplicative.toAdd.injective
  rw [toAdd_pow, toAdd_one]
  ext <;> simp [nsmul_eq_mul, -Nat.cast_pow]

private lemma pow_prime_pow_eq_one_of_mem_baseSubgroup {p n : ℕ} [Fact p.Prime] {hp2 : p ≠ 2}
    {hn : 2 ≤ n} {g : NicoteraGroup p n hp2 hn} (hg : g ∈ baseSubgroup p n hp2 hn) :
    g ^ (p ^ n) = 1 := by
  have hg_eq : g = SemidirectProduct.inl g.left :=
    SemidirectProduct.ext rfl ((mem_baseSubgroup_iff g).mp hg)
  rw [hg_eq]
  exact inl_pow_prime_pow_eq_one g.left

private lemma inl_zpow_eq_of_intCast_eq {p n : ℕ} [Fact p.Prime] {hp2 : p ≠ 2} {hn : 2 ≤ n}
    (c : Multiplicative (ZMod (p ^ n) × ZMod (p ^ n))) {k₁ k₂ : ℤ}
    (hk : (k₁ : ZMod (p ^ n)) = (k₂ : ZMod (p ^ n))) :
    (SemidirectProduct.inl (φ := nicoteraAction p n hp2 hn) c) ^ k₁ =
      (SemidirectProduct.inl (φ := nicoteraAction p n hp2 hn) c) ^ k₂ := by
  rw [← SemidirectProduct.inl.map_zpow, ← SemidirectProduct.inl.map_zpow,
    SemidirectProduct.inl_inj]
  apply Multiplicative.toAdd.injective
  ext <;> simp [toAdd_zpow, zsmul_eq_mul, hk]

private lemma orderOf_inl_eq_of_mul_x_zpow_orderOf {p n : ℕ} [Fact p.Prime] {hp2 : p ≠ 2}
    {hn : 2 ≤ n} (g : NicoteraGroup p n hp2 hn) (hg : orderOf g = p ^ n) :
    orderOf (SemidirectProduct.inl (φ := nicoteraAction p n hp2 hn) g.left) = p ^ n := by
  have hp : p.Prime := Fact.out
  set y : NicoteraGroup p n hp2 hn := SemidirectProduct.inl g.left
  have hy_pow : y ^ (p ^ n) = 1 := inl_pow_prime_pow_eq_one g.left
  have hy_dvd : orderOf y ∣ p ^ n := orderOf_dvd_of_pow_eq_one hy_pow
  obtain ⟨k, hk_le, hk⟩ := (Nat.dvd_prime_pow hp).mp hy_dvd
  rcases eq_or_lt_of_le hk_le with rfl | hk_lt
  · exact hk
  · exfalso
    have hy_sub : y ^ (p ^ (n - 1)) = 1 := by
      rw [← orderOf_dvd_iff_pow_eq_one, hk]
      exact Nat.pow_dvd_pow p (by omega)
    have hg_sub : g ^ (p ^ (n - 1)) = 1 := by
      conv_lhs => rw [eq_inl_mul_x_zpow g]
      rw [inl_mul_x_zpow_pow_prime_pow, hy_sub]
    have hdvd : p ^ n ∣ p ^ (n - 1) := by
      rw [← hg]
      exact orderOf_dvd_of_pow_eq_one hg_sub
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
    omega

private lemma zpowers_inf_eq_bot_of_pow_prime_pow {G : Type*} [Group G] {p n : ℕ}
    (hp : p.Prime) (hn : 1 ≤ n) {u v : G} (hu : orderOf u = p ^ n) (hv : orderOf v = p ^ n)
    (hinf : Subgroup.zpowers (u ^ (p ^ (n - 1))) ⊓ Subgroup.zpowers (v ^ (p ^ (n - 1))) = ⊥) :
    Subgroup.zpowers u ⊓ Subgroup.zpowers v = ⊥ := by
  rw [eq_bot_iff]
  rintro w ⟨hwu, hwv⟩
  by_contra hw1
  have hwu_pow : w ^ (p ^ n) = 1 := by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hwu
    rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast,
      ← hu, pow_orderOf_eq_one, one_zpow]
  obtain ⟨r, _, hr⟩ := (Nat.dvd_prime_pow hp).mp (orderOf_dvd_of_pow_eq_one hwu_pow)
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    rw [hr_eq, pow_zero] at hr
    exact hw1 (orderOf_eq_one_iff.mp hr)
  set z : G := w ^ (p ^ (r - 1))
  have hz1 : z ≠ 1 := by
    intro hz
    have hdvd : orderOf w ∣ p ^ (r - 1) := orderOf_dvd_of_pow_eq_one hz
    rw [hr] at hdvd
    have hle := (Nat.pow_dvd_pow_iff_le_right hp.one_lt).mp hdvd
    omega
  have hzp : z ^ p = 1 := by
    dsimp [z]
    rw [← pow_mul, ← pow_succ, Nat.sub_add_cancel hr_pos, ← hr, pow_orderOf_eq_one]
  have hz_mem : ∀ {g : G}, orderOf g = p ^ n → z ∈ Subgroup.zpowers g →
      z ∈ Subgroup.zpowers (g ^ (p ^ (n - 1))) := by
    intro g hg hzg
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hzg
    have hgp : g ^ (k * (p : ℤ)) = 1 := by
      rw [zpow_mul, hk, zpow_natCast, hzp]
    have hdvd : (p ^ n : ℤ) ∣ k * (p : ℤ) := by
      have h0 := orderOf_dvd_iff_zpow_eq_one.mpr hgp
      rwa [hg, Nat.cast_pow] at h0
    have hpow_eq : (p ^ n : ℤ) = (p ^ (n - 1) : ℤ) * (p : ℤ) := by
      norm_cast
      rw [← pow_succ, Nat.sub_add_cancel hn]
    rw [hpow_eq] at hdvd
    have hdvd' : (p ^ (n - 1) : ℤ) ∣ k :=
      Int.dvd_of_mul_dvd_mul_right (Nat.cast_ne_zero.mpr hp.ne_zero) hdvd
    obtain ⟨q, rfl⟩ := hdvd'
    rw [← hk, zpow_mul, ← Nat.cast_pow, zpow_natCast]
    exact Subgroup.mem_zpowers_iff.mpr ⟨q, rfl⟩
  have hzu : z ∈ Subgroup.zpowers (u ^ (p ^ (n - 1))) :=
    hz_mem hu (Subgroup.pow_mem _ hwu _)
  have hzv : z ∈ Subgroup.zpowers (v ^ (p ^ (n - 1))) :=
    hz_mem hv (Subgroup.pow_mem _ hwv _)
  have hz_bot : z ∈ (⊥ : Subgroup G) := by
    rw [← hinf]
    exact ⟨hzu, hzv⟩
  exact hz1 (Subgroup.mem_bot.mp hz_bot)

private lemma inv_mul_a_mem_baseSubgroup (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    (φ : MulAut (NicoteraGroup p n hp2 hn)) :
    (a p n hp2 hn)⁻¹ * φ (a p n hp2 hn) ∈ baseSubgroup p n hp2 hn := by
  have hp : p.Prime := Fact.out
  by_contra hnot
  set a0 := a p n hp2 hn
  set b0 := b p n hp2 hn
  set x0 := x p n hp2 hn
  have ha0_A : a0 ∈ baseSubgroup p n hp2 hn :=
    (mem_baseSubgroup_iff a0).mpr (right_a p n hp2 hn)
  have hφa_not : φ a0 ∉ baseSubgroup p n hp2 hn := by
    intro hmem
    exact hnot (mul_mem (inv_mem ha0_A) hmem)
  set ay : NicoteraGroup p n hp2 hn := SemidirectProduct.inl (φ a0).left
  set bt : NicoteraGroup p n hp2 hn := SemidirectProduct.inl (φ b0).left
  set α : ℤ := (ZMod.cast (Multiplicative.toAdd (φ a0).right) : ℤ)
  set β : ℤ := (ZMod.cast (Multiplicative.toAdd (φ b0).right) : ℤ)
  have hφa_eq : φ a0 = ay * x0 ^ α := eq_inl_mul_x_zpow (φ a0)
  have hφb_eq : φ b0 = bt * x0 ^ β := eq_inl_mul_x_zpow (φ b0)
  have hxα_ne : x0 ^ α ≠ 1 := by
    intro hx1
    have hr1 : (φ a0).right = 1 := by
      have h1 := congrArg SemidirectProduct.right hφa_eq
      rw [SemidirectProduct.mul_right, hx1, SemidirectProduct.one_right,
        SemidirectProduct.right_inl, one_mul] at h1
      exact h1
    exact hφa_not ((mem_baseSubgroup_iff (φ a0)).mpr hr1)
  have hord_φa : orderOf (φ a0) = p ^ n := by
    rw [MulEquiv.orderOf_eq, orderOf_a]
  have hord_φb : orderOf (φ b0) = p ^ n := by
    rw [MulEquiv.orderOf_eq, orderOf_b]
  have hord_ay : orderOf ay = p ^ n :=
    orderOf_inl_eq_of_mul_x_zpow_orderOf (φ a0) hord_φa
  have hord_bt : orderOf bt = p ^ n :=
    orderOf_inl_eq_of_mul_x_zpow_orderOf (φ b0) hord_φb
  have hpow_a : (φ a0) ^ (p ^ (n - 1)) = ay ^ (p ^ (n - 1)) := by
    rw [hφa_eq, inl_mul_x_zpow_pow_prime_pow]
  have hpow_b : (φ b0) ^ (p ^ (n - 1)) = bt ^ (p ^ (n - 1)) := by
    rw [hφb_eq, inl_mul_x_zpow_pow_prime_pow]
  have hinf_φ : Subgroup.zpowers (φ a0) ⊓ Subgroup.zpowers (φ b0) = ⊥ := by
    rw [eq_bot_iff]
    rintro g ⟨hga, hgb⟩
    obtain ⟨ka, hka⟩ := Subgroup.mem_zpowers_iff.mp hga
    obtain ⟨kb, hkb⟩ := Subgroup.mem_zpowers_iff.mp hgb
    have h1 : φ.symm g ∈ Subgroup.zpowers a0 ⊓ Subgroup.zpowers b0 := by
      refine ⟨Subgroup.mem_zpowers_iff.mpr ⟨ka, ?_⟩, Subgroup.mem_zpowers_iff.mpr ⟨kb, ?_⟩⟩
      · rw [← hka, map_zpow, MulEquiv.symm_apply_apply]
      · rw [← hkb, map_zpow, MulEquiv.symm_apply_apply]
    rw [zpowers_a_inf_zpowers_b, Subgroup.mem_bot] at h1
    rw [Subgroup.mem_bot, ← MulEquiv.apply_symm_apply φ g, h1, map_one]
  have hinf_pow :
      Subgroup.zpowers (ay ^ (p ^ (n - 1))) ⊓ Subgroup.zpowers (bt ^ (p ^ (n - 1))) = ⊥ := by
    rw [← hpow_a, ← hpow_b, eq_bot_iff]
    rintro g ⟨hga, hgb⟩
    have hg' : g ∈ Subgroup.zpowers (φ a0) ⊓ Subgroup.zpowers (φ b0) :=
      ⟨Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _) hga,
       Subgroup.zpowers_le.mpr (Subgroup.pow_mem _ (Subgroup.mem_zpowers _) _) hgb⟩
    rwa [hinf_φ] at hg'
  have hinf_ab : Subgroup.zpowers ay ⊓ Subgroup.zpowers bt = ⊥ :=
    zpowers_inf_eq_bot_of_pow_prime_pow hp (by omega) hord_ay hord_bt hinf_pow
  have hab_comm : a0 * b0 = b0 * a0 := by
    apply SemidirectProduct.ext
    · simp only [a0, b0, a_def, b_def, SemidirectProduct.mul_left, SemidirectProduct.right_inl,
        map_one, MulAut.one_apply, SemidirectProduct.left_inl]
      rw [mul_comm]
    · simp [a0, b0]
  have hφ_comm : (ay * x0 ^ α) * (bt * x0 ^ β) = (bt * x0 ^ β) * (ay * x0 ^ α) := by
    rw [← hφa_eq, ← hφb_eq, ← map_mul, ← map_mul, hab_comm]
  have hx_comm : x0 ^ α * x0 ^ β = x0 ^ β * x0 ^ α := by
    rw [← zpow_add, ← zpow_add, add_comm]
  have hrel : ay * (x0 ^ α * bt * (x0 ^ α)⁻¹) = bt * (x0 ^ β * ay * (x0 ^ β)⁻¹) := by
    apply mul_right_cancel (b := x0 ^ α * x0 ^ β)
    calc ay * (x0 ^ α * bt * (x0 ^ α)⁻¹) * (x0 ^ α * x0 ^ β)
        = (ay * x0 ^ α) * (bt * x0 ^ β) := by group
      _ = (bt * x0 ^ β) * (ay * x0 ^ α) := hφ_comm
      _ = bt * (x0 ^ β * ay * (x0 ^ β)⁻¹) * (x0 ^ β * x0 ^ α) := by group
      _ = bt * (x0 ^ β * ay * (x0 ^ β)⁻¹) * (x0 ^ α * x0 ^ β) := by rw [hx_comm]
  have hay_N : (Subgroup.zpowers ay).Normal :=
    zpowers_normal_of_mem_baseSubgroup p n hp2 hn (φ a0).left
  have hbt_N : (Subgroup.zpowers bt).Normal :=
    zpowers_normal_of_mem_baseSubgroup p n hp2 hn (φ b0).left
  have hu2_mem : x0 ^ β * ay * (x0 ^ β)⁻¹ ∈ Subgroup.zpowers ay :=
    hay_N.conj_mem ay (Subgroup.mem_zpowers ay) (x0 ^ β)
  have hv2_mem : x0 ^ α * bt * (x0 ^ α)⁻¹ ∈ Subgroup.zpowers bt :=
    hbt_N.conj_mem bt (Subgroup.mem_zpowers bt) (x0 ^ α)
  have hay_A : ay ∈ baseSubgroup p n hp2 hn := (mem_baseSubgroup_iff ay).mpr rfl
  have hbt_A : bt ∈ baseSubgroup p n hp2 hn := (mem_baseSubgroup_iff bt).mpr rfl
  have hu2_A : x0 ^ β * ay * (x0 ^ β)⁻¹ ∈ baseSubgroup p n hp2 hn :=
    (Subgroup.zpowers_le.mpr hay_A) hu2_mem
  have hv2_A : x0 ^ α * bt * (x0 ^ α)⁻¹ ∈ baseSubgroup p n hp2 hn :=
    (Subgroup.zpowers_le.mpr hbt_A) hv2_mem
  have heq_diff : ay * (x0 ^ β * ay * (x0 ^ β)⁻¹)⁻¹ = bt * (x0 ^ α * bt * (x0 ^ α)⁻¹)⁻¹ := by
    let instComm : CommGroup (baseSubgroup p n hp2 hn) := ⟨mul_comm'⟩
    have hrel_A :
        (⟨ay, hay_A⟩ : baseSubgroup p n hp2 hn) * ⟨x0 ^ α * bt * (x0 ^ α)⁻¹, hv2_A⟩ =
          ⟨bt, hbt_A⟩ * ⟨x0 ^ β * ay * (x0 ^ β)⁻¹, hu2_A⟩ := Subtype.ext hrel
    have hdiff_A :
        (⟨ay, hay_A⟩ : baseSubgroup p n hp2 hn) * (⟨x0 ^ β * ay * (x0 ^ β)⁻¹, hu2_A⟩)⁻¹ =
          ⟨bt, hbt_A⟩ * (⟨x0 ^ α * bt * (x0 ^ α)⁻¹, hv2_A⟩)⁻¹ := by
      calc (⟨ay, hay_A⟩ : baseSubgroup p n hp2 hn) * (⟨x0 ^ β * ay * (x0 ^ β)⁻¹, hu2_A⟩)⁻¹
          = (⟨ay, hay_A⟩ * ⟨x0 ^ α * bt * (x0 ^ α)⁻¹, hv2_A⟩) *
              (⟨x0 ^ α * bt * (x0 ^ α)⁻¹, hv2_A⟩)⁻¹ *
              (⟨x0 ^ β * ay * (x0 ^ β)⁻¹, hu2_A⟩)⁻¹ := by group
        _ = (⟨bt, hbt_A⟩ * ⟨x0 ^ β * ay * (x0 ^ β)⁻¹, hu2_A⟩) *
              (⟨x0 ^ α * bt * (x0 ^ α)⁻¹, hv2_A⟩)⁻¹ *
              (⟨x0 ^ β * ay * (x0 ^ β)⁻¹, hu2_A⟩)⁻¹ := by rw [hrel_A]
        _ = ⟨bt, hbt_A⟩ * (⟨x0 ^ α * bt * (x0 ^ α)⁻¹, hv2_A⟩)⁻¹ *
              (⟨x0 ^ β * ay * (x0 ^ β)⁻¹, hu2_A⟩ *
                (⟨x0 ^ β * ay * (x0 ^ β)⁻¹, hu2_A⟩)⁻¹) := by ac_rfl
        _ = ⟨bt, hbt_A⟩ * (⟨x0 ^ α * bt * (x0 ^ α)⁻¹, hv2_A⟩)⁻¹ := by
              rw [mul_inv_cancel, mul_one]
    exact congrArg Subtype.val hdiff_A
  have hmem_inf : bt * (x0 ^ α * bt * (x0 ^ α)⁻¹)⁻¹ ∈
      Subgroup.zpowers ay ⊓ Subgroup.zpowers bt := by
    refine ⟨?_, (Subgroup.zpowers bt).mul_mem (Subgroup.mem_zpowers bt)
      ((Subgroup.zpowers bt).inv_mem hv2_mem)⟩
    rw [← heq_diff]
    exact (Subgroup.zpowers ay).mul_mem (Subgroup.mem_zpowers ay)
      ((Subgroup.zpowers ay).inv_mem hu2_mem)
  rw [hinf_ab, Subgroup.mem_bot] at hmem_inf
  have hx_bt : x0 ^ α * bt = bt * x0 ^ α := by
    have h1 : bt = x0 ^ α * bt * (x0 ^ α)⁻¹ := eq_of_mul_inv_eq_one hmem_inf
    calc x0 ^ α * bt = (x0 ^ α * bt * (x0 ^ α)⁻¹) * x0 ^ α := by group
      _ = bt * x0 ^ α := by rw [← h1]
  exact hxα_ne (zpow_x_comm_eq_one_of_orderOf p n hp2 hn hord_bt hx_bt)

/-- Step `(*)` (`main.tex:147–159`): for every `φ : MulAut (NicoteraGroup p n hp2 hn)` and every
`c ∈ baseSubgroup p n hp2 hn`, `c⁻¹ * φ c ∈ baseSubgroup p n hp2 hn` (and hence
`φ c ∈ baseSubgroup p n hp2 hn`). -/
theorem inv_mul_mem_baseSubgroup_of_mem (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    (φ : MulAut (NicoteraGroup p n hp2 hn)) {c : NicoteraGroup p n hp2 hn}
    (hc : c ∈ baseSubgroup p n hp2 hn) :
    c⁻¹ * φ c ∈ baseSubgroup p n hp2 hn := by
  have ha_mem : a p n hp2 hn ∈ baseSubgroup p n hp2 hn :=
    (mem_baseSubgroup_iff _).mpr (right_a p n hp2 hn)
  have hb_mem : b p n hp2 hn ∈ baseSubgroup p n hp2 hn :=
    (mem_baseSubgroup_iff _).mpr (right_b p n hp2 hn)
  have hφa : φ (a p n hp2 hn) ∈ baseSubgroup p n hp2 hn := by
    have h1 := inv_mul_a_mem_baseSubgroup p n hp2 hn φ
    simpa using mul_mem ha_mem h1
  have hφb : φ (b p n hp2 hn) ∈ baseSubgroup p n hp2 hn := by
    let ψ : MulAut (NicoteraGroup p n hp2 hn) := MulAut.congr (swapAut p n hp2 hn) φ
    have hψa : ψ (a p n hp2 hn) ∈ baseSubgroup p n hp2 hn := by
      have h1 := inv_mul_a_mem_baseSubgroup p n hp2 hn ψ
      simpa using mul_mem ha_mem h1
    have hswap : swapAut p n hp2 hn (φ (b p n hp2 hn)) ∈ baseSubgroup p n hp2 hn := by
      have hsymm : (swapAut p n hp2 hn).symm (a p n hp2 hn) = b p n hp2 hn := by
        rw [← swapAut_b p n hp2 hn, MulEquiv.symm_apply_apply]
      simpa [ψ, MulAut.congr_apply, hsymm] using hψa
    exact (swapAut_mem_baseSubgroup_iff (φ (b p n hp2 hn))).mp hswap
  have hsub : baseSubgroup p n hp2 hn ≤ (baseSubgroup p n hp2 hn).comap φ.toMonoidHom := by
    conv_lhs => rw [← zpowers_a_sup_zpowers_b]
    exact sup_le (Subgroup.zpowers_le.mpr hφa) (Subgroup.zpowers_le.mpr hφb)
  exact mul_mem (inv_mem hc) (hsub hc)

/-- Step 2 (`main.tex:161–164`): for every `φ : MulAut (NicoteraGroup p n hp2 hn)`,
`(x p n hp2 hn)⁻¹ * φ (x p n hp2 hn) ∈ baseSubgroup p n hp2 hn`. -/
theorem inv_mul_x_mem_baseSubgroup (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    (φ : MulAut (NicoteraGroup p n hp2 hn)) :
    (x p n hp2 hn)⁻¹ * φ (x p n hp2 hn) ∈ baseSubgroup p n hp2 hn := by
  have hp : p.Prime := Fact.out
  set a0 := a p n hp2 hn
  set x0 := x p n hp2 hn
  have ha0_A : a0 ∈ baseSubgroup p n hp2 hn :=
    (mem_baseSubgroup_iff a0).mpr (right_a p n hp2 hn)
  have hφa_A : φ a0 ∈ baseSubgroup p n hp2 hn := by
    have h1 := inv_mul_mem_baseSubgroup_of_mem p n hp2 hn φ ha0_A
    simpa using mul_mem ha0_A h1
  have hφa_eq : φ a0 = SemidirectProduct.inl (φ a0).left :=
    SemidirectProduct.ext rfl ((mem_baseSubgroup_iff (φ a0)).mp hφa_A)
  have hord_φa : orderOf (φ a0) = p ^ n := by
    rw [MulEquiv.orderOf_eq, orderOf_a]
  set lam : ℤ := (ZMod.cast (Multiplicative.toAdd (φ x0).right) : ℤ)
  set s : NicoteraGroup p n hp2 hn := SemidirectProduct.inl (φ x0).left
  have hs_A : s ∈ baseSubgroup p n hp2 hn := (mem_baseSubgroup_iff s).mpr rfl
  have hφx_eq : φ x0 = s * x0 ^ lam := eq_inl_mul_x_zpow (φ x0)
  have hconj_a : x0⁻¹ * a0 * x0 = a0 ^ (1 + p) := by
    simpa [x0, a0, a_def] using conj_inl_x p n hp2 hn (Multiplicative.ofAdd (1, 0))
  have hconj_φa : (φ x0)⁻¹ * φ a0 * φ x0 = (φ a0) ^ (1 + p) := by
    calc (φ x0)⁻¹ * φ a0 * φ x0
        = φ (x0⁻¹ * a0 * x0) := by simp [map_mul, map_inv]
      _ = φ (a0 ^ (1 + p)) := by rw [hconj_a]
      _ = (φ a0) ^ (1 + p) := map_pow φ a0 (1 + p)
  have hcomm_s : s⁻¹ * φ a0 * s = φ a0 := by
    let instComm : CommGroup (baseSubgroup p n hp2 hn) := ⟨mul_comm'⟩
    have hs_eq : (⟨s, hs_A⟩ : baseSubgroup p n hp2 hn)⁻¹ * ⟨φ a0, hφa_A⟩ * ⟨s, hs_A⟩ =
        ⟨φ a0, hφa_A⟩ := by
      rw [mul_comm (⟨s, hs_A⟩ : baseSubgroup p n hp2 hn)⁻¹ ⟨φ a0, hφa_A⟩, mul_assoc,
        inv_mul_cancel, mul_one]
    exact congrArg Subtype.val hs_eq
  have hconj_lam : (x0 ^ lam)⁻¹ * φ a0 * x0 ^ lam = (φ a0) ^ (1 + p) := by
    calc (x0 ^ lam)⁻¹ * φ a0 * x0 ^ lam
        = (x0 ^ lam)⁻¹ * (s⁻¹ * φ a0 * s) * x0 ^ lam := by rw [hcomm_s]
      _ = (s * x0 ^ lam)⁻¹ * φ a0 * (s * x0 ^ lam) := by group
      _ = (φ x0)⁻¹ * φ a0 * φ x0 := by rw [← hφx_eq]
      _ = (φ a0) ^ (1 + p) := hconj_φa
  set u : ℤ :=
    (ZMod.cast (((nicoteraScaleUnit p n ^ lam : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) : ℤ)
  have hconj_u : (x0 ^ lam)⁻¹ * φ a0 * x0 ^ lam = (φ a0) ^ u := by
    conv_lhs => rw [hφa_eq]
    rw [conj_inl_x_zpow, SemidirectProduct.inl.map_zpow, ← hφa_eq]
  have hpow_eq : (φ a0) ^ u = (φ a0) ^ ((1 + p : ℕ) : ℤ) := by
    rw [← hconj_u, hconj_lam, zpow_natCast]
  have hpow_sub : (φ a0) ^ (u - ((1 + p : ℕ) : ℤ)) = 1 := by
    rw [zpow_sub, hpow_eq, mul_inv_cancel]
  have hdvd : (p ^ n : ℤ) ∣ u - ((1 + p : ℕ) : ℤ) := by
    have h0 := orderOf_dvd_iff_zpow_eq_one.mpr hpow_sub
    rwa [hord_φa, Nat.cast_pow] at h0
  have hzmod :
      (((nicoteraScaleUnit p n ^ lam : (ZMod (p ^ n))ˣ) : ZMod (p ^ n))) =
        1 + (p : ZMod (p ^ n)) := by
    have h0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ n)).mpr hdvd
    push_cast at h0
    rw [ZMod.intCast_zmod_cast] at h0
    exact sub_eq_zero.mp h0
  have hmod : lam ≡ 1 [ZMOD (p ^ (n - 1) : ℤ)] :=
    (coe_nicoteraScaleUnit_zpow_eq_self_iff hp hp2 hn lam).mp hzmod
  have hx_lam : x0 ^ lam = x0 := by
    have hdvd_x : (p ^ (n - 1) : ℤ) ∣ lam - 1 := Int.modEq_iff_dvd.mp hmod.symm
    have hsub1 : x0 ^ (lam - 1) = 1 := by
      rw [← orderOf_dvd_iff_zpow_eq_one, orderOf_x]
      exact_mod_cast hdvd_x
    calc x0 ^ lam = x0 ^ (lam - 1) * x0 := by rw [← zpow_add_one, sub_add_cancel]
      _ = x0 := by rw [hsub1, one_mul]
  rw [hφx_eq, hx_lam, mem_baseSubgroup_iff, SemidirectProduct.mul_right,
    SemidirectProduct.inv_right, SemidirectProduct.mul_right, SemidirectProduct.right_inl,
    one_mul, inv_mul_cancel]

private lemma inv_mul_zpow_mem_zpowers {G : Type*} [Group G] (φ : MulAut G) {x c : G}
    (hc : x⁻¹ * φ x = c) (hN : (Subgroup.zpowers c).Normal) (α : ℤ) :
    (x ^ α)⁻¹ * φ (x ^ α) ∈ Subgroup.zpowers c := by
  have hc_mem : c ∈ Subgroup.zpowers c := Subgroup.mem_zpowers c
  have hinv_mem : x * φ x⁻¹ ∈ Subgroup.zpowers c := by
    have heq : x * φ x⁻¹ = x * c⁻¹ * x⁻¹ := by
      rw [← hc, map_inv]
      group
    rw [heq]
    exact hN.conj_mem c⁻¹ (inv_mem hc_mem) x
  induction α using Int.induction_on with
  | zero => simp
  | succ k ih =>
    have hstep : (x ^ ((k : ℤ) + 1))⁻¹ * φ (x ^ ((k : ℤ) + 1)) =
        (x⁻¹ * ((x ^ (k : ℤ))⁻¹ * φ (x ^ (k : ℤ))) * x) * (x⁻¹ * φ x) := by
      rw [zpow_add_one, map_mul, mul_inv_rev]
      group
    rw [hstep, hc]
    exact mul_mem (by simpa using hN.conj_mem _ ih x⁻¹) hc_mem
  | pred k ih =>
    have hstep : (x ^ (-(k : ℤ) - 1))⁻¹ * φ (x ^ (-(k : ℤ) - 1)) =
        (x * ((x ^ (-(k : ℤ)))⁻¹ * φ (x ^ (-(k : ℤ)))) * x⁻¹) * (x * φ x⁻¹) := by
      rw [zpow_sub_one, map_mul, mul_inv_rev, inv_inv]
      group
    rw [hstep]
    exact mul_mem (hN.conj_mem _ ih x) hinv_mem

private lemma nat_coprime_one_add_mul_prime_pow (p l n : ℕ) :
    Nat.Coprime (1 + l * p) (p ^ n) := by
  refine Nat.Coprime.pow_right n ?_
  rw [add_comm, mul_comm, Nat.coprime_comm, Nat.coprime_mul_left_add_right]
  exact Nat.coprime_one_right p

/-- Step 3 (`main.tex:166–173`): the `φ`-twisted commutators of powers of `x` fill out
`Subgroup.zpowers (x⁻¹ * φ x)`. -/
theorem twistedUnitClass_x_zpow_eq_zpowers (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    (φ : MulAut (NicoteraGroup p n hp2 hn)) :
    Set.range (fun α : ℤ ↦ ((x p n hp2 hn) ^ α)⁻¹ * φ ((x p n hp2 hn) ^ α)) =
      (Subgroup.zpowers ((x p n hp2 hn)⁻¹ * φ (x p n hp2 hn)) :
        Set (NicoteraGroup p n hp2 hn)) := by
  have hp : p.Prime := Fact.out
  set x0 := x p n hp2 hn
  set c : NicoteraGroup p n hp2 hn := x0⁻¹ * φ x0
  have hcA : c ∈ baseSubgroup p n hp2 hn := inv_mul_x_mem_baseSubgroup p n hp2 hn φ
  have hc_eq : c = SemidirectProduct.inl c.left :=
    SemidirectProduct.ext rfl ((mem_baseSubgroup_iff c).mp hcA)
  have hN : (Subgroup.zpowers c).Normal := zpowers_normal_of_mem_baseSubgroup' p n hp2 hn hcA
  set V : Set (NicoteraGroup p n hp2 hn) :=
    Set.range fun α : ℤ ↦ (x0 ^ α)⁻¹ * φ (x0 ^ α)
  have hsub : V ⊆ (Subgroup.zpowers c : Set (NicoteraGroup p n hp2 hn)) := by
    rintro _ ⟨α, rfl⟩
    exact inv_mul_zpow_mem_zpowers φ rfl hN α
  set H : Subgroup (NicoteraGroup p n hp2 hn) := Subgroup.zpowers x0
  set K : Subgroup H := (TauCeti.fixedSubgroup φ.toMonoidHom).comap H.subtype
  have hH_comm : ∀ y₁ y₂ : H, y₁ * y₂ = y₂ * y₁ := by
    rintro ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    obtain ⟨α₁, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy₁
    obtain ⟨α₂, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy₂
    apply Subtype.ext
    change x0 ^ α₁ * x0 ^ α₂ = x0 ^ α₂ * x0 ^ α₁
    rw [← zpow_add, ← zpow_add, add_comm]
  have hK_norm : K.Normal := ⟨fun g hg h ↦ by
    have hcomm : h * g * h⁻¹ = g := by rw [hH_comm h g, mul_inv_cancel_right]
    rwa [hcomm]⟩
  have hrel_iff : ∀ y₁ y₂ : H,
      QuotientGroup.leftRel K y₁ y₂ ↔ (y₁.1)⁻¹ * φ y₁.1 = (y₂.1)⁻¹ * φ y₂.1 := by
    intro y₁ y₂
    rw [QuotientGroup.leftRel_apply]
    change y₁⁻¹ * y₂ ∈ K ↔ (y₁.1)⁻¹ * φ y₁.1 = (y₂.1)⁻¹ * φ y₂.1
    rw [Subgroup.mem_comap, TauCeti.mem_fixedSubgroup, MulEquiv.coe_toMonoidHom]
    have hswap : (y₁⁻¹ * y₂).1 = y₂.1 * (y₁.1)⁻¹ := by
      have h1 := congrArg Subtype.val (hH_comm y₁⁻¹ y₂)
      simpa using h1
    rw [Subgroup.coe_subtype, hswap, map_mul, map_inv]
    constructor
    · intro hfix
      calc (y₁.1)⁻¹ * φ y₁.1
          = (y₂.1)⁻¹ * (y₂.1 * (y₁.1)⁻¹) * φ y₁.1 := by group
        _ = (y₂.1)⁻¹ * (φ y₂.1 * (φ y₁.1)⁻¹) * φ y₁.1 := by rw [hfix]
        _ = (y₂.1)⁻¹ * φ y₂.1 := by group
    · intro heq
      calc φ y₂.1 * (φ y₁.1)⁻¹
          = y₂.1 * ((y₂.1)⁻¹ * φ y₂.1) * (φ y₁.1)⁻¹ := by group
        _ = y₂.1 * ((y₁.1)⁻¹ * φ y₁.1) * (φ y₁.1)⁻¹ := by rw [heq]
        _ = y₂.1 * (y₁.1)⁻¹ := by group
  have himg : ∀ y : H, (y.1)⁻¹ * φ y.1 ∈ V := by
    intro y
    obtain ⟨α, hα⟩ := Subgroup.mem_zpowers_iff.mp y.2
    exact ⟨α, by rw [← hα]⟩
  let f : H ⧸ K → ↥V :=
    Quotient.lift (fun y : H ↦ (⟨(y.1)⁻¹ * φ y.1, himg y⟩ : ↥V)) fun y₁ y₂ h ↦
      Subtype.ext ((hrel_iff y₁ y₂).mp h)
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · intro q₁ q₂ hq
      induction q₁ using Quotient.inductionOn' with | h y₁ =>
      induction q₂ using Quotient.inductionOn' with | h y₂ =>
      apply Quotient.sound'
      exact (hrel_iff y₁ y₂).mpr (congrArg Subtype.val hq)
    · rintro ⟨_, ⟨α, rfl⟩⟩
      exact ⟨QuotientGroup.mk ⟨x0 ^ α, zpow_mem (Subgroup.mem_zpowers x0) α⟩, rfl⟩
  have hcard_H : Nat.card H = p ^ (n - 1) := by
    rw [Nat.card_zpowers, orderOf_x]
  have hcard_V : Nat.card ↥V = K.index := by
    rw [← Nat.card_congr (Equiv.ofBijective f hf_bij), Subgroup.index_eq_card]
  have hidx_dvd : K.index ∣ p ^ (n - 1) := by
    have hmul : K.index * Nat.card K = p ^ (n - 1) := by
      rw [Subgroup.index_mul_card, hcard_H]
    exact ⟨Nat.card K, hmul.symm⟩
  obtain ⟨k, _, hk⟩ := (Nat.dvd_prime_pow hp).mp hidx_dvd
  have hx_mem_H : x0 ∈ H := Subgroup.mem_zpowers x0
  have hx_pow_mem : (⟨x0, hx_mem_H⟩ : H) ^ K.index ∈ K :=
    Subgroup.pow_index_mem K ⟨x0, hx_mem_H⟩
  have hφx_pow : φ (x0 ^ (p ^ k)) = x0 ^ (p ^ k) := by
    rw [Subgroup.mem_comap, TauCeti.mem_fixedSubgroup, MulEquiv.coe_toMonoidHom]
      at hx_pow_mem
    simpa [hk] using hx_pow_mem
  have hφx_eq : φ x0 = x0 * c := by simp [c]
  have hxc_pow : (x0 * c) ^ (p ^ k) = x0 ^ (p ^ k) := by
    rw [← hφx_eq, ← map_pow φ x0 (p ^ k), hφx_pow]
  obtain ⟨l, hl⟩ := x_mul_inl_pow_prime_pow p n hp2 hn c.left k
  have hcl : c ^ ((1 + l * p) * p ^ k) = 1 := by
    have hl' : (x0 * c) ^ (p ^ k) = x0 ^ (p ^ k) * c ^ ((1 + l * p) * p ^ k) := by
      simpa [← hc_eq] using hl
    rw [hxc_pow] at hl'
    exact mul_left_cancel (a := x0 ^ (p ^ k)) (by simpa using hl'.symm)
  have hc_pn : c ^ (p ^ n) = 1 := pow_prime_pow_eq_one_of_mem_baseSubgroup hcA
  have hord_c_dvd : orderOf c ∣ p ^ n := orderOf_dvd_of_pow_eq_one hc_pn
  have hcop : Nat.Coprime (orderOf c) (1 + l * p) :=
    (nat_coprime_one_add_mul_prime_pow p l n).symm.coprime_dvd_left hord_c_dvd
  have hord_dvd_pk : orderOf c ∣ p ^ k :=
    hcop.dvd_of_dvd_mul_left (orderOf_dvd_of_pow_eq_one hcl)
  have hncard_le : (Subgroup.zpowers c : Set (NicoteraGroup p n hp2 hn)).ncard ≤ V.ncard := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    change Nat.card (Subgroup.zpowers c) ≤ Nat.card ↥V
    rw [Nat.card_zpowers, hcard_V, hk]
    exact Nat.le_of_dvd (pow_pos hp.pos k) hord_dvd_pk
  exact Set.eq_of_subset_of_ncard_le hsub hncard_le (Set.toFinite _)

private def baseTwistedCommHom (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n)
    (φ : MulAut (NicoteraGroup p n hp2 hn)) :
    baseSubgroup p n hp2 hn →* baseSubgroup p n hp2 hn where
  toFun d := ⟨d.1⁻¹ * φ d.1, inv_mul_mem_baseSubgroup_of_mem p n hp2 hn φ d.2⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' d₁ d₂ := by
    apply Subtype.ext
    have hc_mem : d₁.1⁻¹ * φ d₁.1 ∈ baseSubgroup p n hp2 hn :=
      inv_mul_mem_baseSubgroup_of_mem p n hp2 hn φ d₁.2
    have hcomm : d₂.1⁻¹ * (d₁.1⁻¹ * φ d₁.1) = (d₁.1⁻¹ * φ d₁.1) * d₂.1⁻¹ := by
      have h1 := congrArg Subtype.val
        (mul_comm' (d₂⁻¹ : baseSubgroup p n hp2 hn) ⟨d₁.1⁻¹ * φ d₁.1, hc_mem⟩)
      simpa using h1
    change (d₁.1 * d₂.1)⁻¹ * φ (d₁.1 * d₂.1) = (d₁.1⁻¹ * φ d₁.1) * (d₂.1⁻¹ * φ d₂.1)
    calc (d₁.1 * d₂.1)⁻¹ * φ (d₁.1 * d₂.1)
        = d₂.1⁻¹ * (d₁.1⁻¹ * φ d₁.1) * φ d₂.1 := by simp [map_mul, mul_assoc]
      _ = (d₁.1⁻¹ * φ d₁.1) * (d₂.1⁻¹ * φ d₂.1) := by rw [hcomm, mul_assoc]

/-- Step 4 (`main.tex:175–181`): every automorphism `φ : MulAut (NicoteraGroup p n hp2 hn)` has
`twistedUnitClass φ.toMonoidHom` equal to a subgroup of `baseSubgroup p n hp2 hn`, so
`NicoteraGroup p n hp2 hn` satisfies `HasTwistedUnitSubgroupProperty`. -/
theorem hasTwistedUnitSubgroupProperty (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hn : 2 ≤ n) :
    HasTwistedUnitSubgroupProperty (NicoteraGroup p n hp2 hn) := by
  rw [hasTwistedUnitSubgroupProperty_iff]
  intro φ
  set x0 := x p n hp2 hn
  set c : NicoteraGroup p n hp2 hn := x0⁻¹ * φ x0
  have hcA : c ∈ baseSubgroup p n hp2 hn := inv_mul_x_mem_baseSubgroup p n hp2 hn φ
  have hN : (Subgroup.zpowers c).Normal := zpowers_normal_of_mem_baseSubgroup' p n hp2 hn hcA
  set B : Subgroup (NicoteraGroup p n hp2 hn) :=
    Subgroup.map (baseSubgroup p n hp2 hn).subtype (baseTwistedCommHom p n hp2 hn φ).range
  have hBA : B ≤ baseSubgroup p n hp2 hn := by
    rintro _ ⟨d, _, rfl⟩
    exact d.2
  have hV := twistedUnitClass_x_zpow_eq_zpowers p n hp2 hn φ
  rw [isTwistedUnitSubgroup_def]
  refine ⟨B ⊔ Subgroup.zpowers c, ?_⟩
  ext y
  rw [SetLike.mem_coe, mem_twistedUnitClass_iff, MulEquiv.coe_toMonoidHom]
  constructor
  · intro hy
    rw [Subgroup.mem_sup_of_normal_right] at hy
    obtain ⟨u, huB, v, hvC, rfl⟩ := hy
    obtain ⟨d_sub, ⟨⟨d, hdA⟩, rfl⟩, rfl⟩ := huB
    have hvV : v ∈ Set.range fun α : ℤ ↦ (x0 ^ α)⁻¹ * φ (x0 ^ α) := by
      rw [hV]
      exact hvC
    obtain ⟨ξ, hξ⟩ := hvV
    set u0 : (ZMod (p ^ n))ˣ := (nicoteraScaleUnit p n) ^ ξ
    set β : ℤ := (ZMod.cast ((u0⁻¹ : (ZMod (p ^ n))ˣ) : ZMod (p ^ n)) : ℤ)
    have hcomm_base : d⁻¹ * φ d ∈ baseSubgroup p n hp2 hn :=
      inv_mul_mem_baseSubgroup_of_mem p n hp2 hn φ hdA
    have hcomm_eq : d⁻¹ * φ d = SemidirectProduct.inl (d⁻¹ * φ d).left :=
      SemidirectProduct.ext rfl ((mem_baseSubgroup_iff _).mp hcomm_base)
    have hpow_hom : (d ^ β)⁻¹ * φ (d ^ β) = (d⁻¹ * φ d) ^ β := by
      have h1 := congrArg Subtype.val ((baseTwistedCommHom p n hp2 hn φ).map_zpow ⟨d, hdA⟩ β)
      simpa [baseTwistedCommHom] using h1
    have hconj_comm :
        (x0 ^ ξ)⁻¹ * (d⁻¹ * φ d) ^ β * x0 ^ ξ = d⁻¹ * φ d := by
      have hcast :
          ((β * (ZMod.cast (u0 : ZMod (p ^ n)) : ℤ) : ℤ) : ZMod (p ^ n)) = (1 : ℤ) := by
        dsimp only [β]
        push_cast
        simp
      conv_lhs => rw [hcomm_eq, ← SemidirectProduct.inl.map_zpow]
      rw [conj_inl_x_zpow, SemidirectProduct.inl.map_zpow,
        SemidirectProduct.inl.map_zpow, ← zpow_mul, ← hcomm_eq]
      conv_lhs => rw [hcomm_eq]
      rw [inl_zpow_eq_of_intCast_eq _ hcast, zpow_one, ← hcomm_eq]
    change (x0 ^ ξ)⁻¹ * φ (x0 ^ ξ) = v at hξ
    refine ⟨d ^ β * x0 ^ ξ, ?_⟩
    calc (d ^ β * x0 ^ ξ)⁻¹ * φ (d ^ β * x0 ^ ξ)
        = (x0 ^ ξ)⁻¹ * ((d ^ β)⁻¹ * φ (d ^ β)) * φ (x0 ^ ξ) := by
          simp [map_mul, mul_assoc]
      _ = ((x0 ^ ξ)⁻¹ * (d⁻¹ * φ d) ^ β * x0 ^ ξ) * ((x0 ^ ξ)⁻¹ * φ (x0 ^ ξ)) := by
          rw [hpow_hom]; group
      _ = (d⁻¹ * φ d) * v := by rw [hconj_comm, hξ]
  · rintro ⟨g, rfl⟩
    set f : NicoteraGroup p n hp2 hn := SemidirectProduct.inl g.left
    set α : ℤ := (ZMod.cast (Multiplicative.toAdd g.right) : ℤ)
    have hfA : f ∈ baseSubgroup p n hp2 hn := (mem_baseSubgroup_iff f).mpr rfl
    have hg_eq : g = f * x0 ^ α := eq_inl_mul_x_zpow g
    have hf_comm_A : f⁻¹ * φ f ∈ baseSubgroup p n hp2 hn :=
      inv_mul_mem_baseSubgroup_of_mem p n hp2 hn φ hfA
    have hf_comm_eq : f⁻¹ * φ f = SemidirectProduct.inl (f⁻¹ * φ f).left :=
      SemidirectProduct.ext rfl ((mem_baseSubgroup_iff _).mp hf_comm_A)
    have hf_mem_B : f⁻¹ * φ f ∈ B :=
      ⟨baseTwistedCommHom p n hp2 hn φ ⟨f, hfA⟩, ⟨⟨f, hfA⟩, rfl⟩, rfl⟩
    have hleft_mem_B : (x0 ^ α)⁻¹ * (f⁻¹ * φ f) * x0 ^ α ∈ B := by
      have hconj :
          (x0 ^ α)⁻¹ * (f⁻¹ * φ f) * x0 ^ α =
            (f⁻¹ * φ f) ^ (ZMod.cast (((nicoteraScaleUnit p n) ^ α : (ZMod (p ^ n))ˣ) :
              ZMod (p ^ n)) : ℤ) := by
        calc (x0 ^ α)⁻¹ * (f⁻¹ * φ f) * x0 ^ α
            = (x0 ^ α)⁻¹ * SemidirectProduct.inl (f⁻¹ * φ f).left * x0 ^ α := by
              rw [← hf_comm_eq]
          _ = SemidirectProduct.inl ((f⁻¹ * φ f).left ^
                (ZMod.cast (((nicoteraScaleUnit p n) ^ α : (ZMod (p ^ n))ˣ) :
                  ZMod (p ^ n)) : ℤ)) := conj_inl_x_zpow p n hp2 hn _ α
          _ = (SemidirectProduct.inl (f⁻¹ * φ f).left) ^
                (ZMod.cast (((nicoteraScaleUnit p n) ^ α : (ZMod (p ^ n))ˣ) :
                  ZMod (p ^ n)) : ℤ) :=
                SemidirectProduct.inl.map_zpow _ _
          _ = (f⁻¹ * φ f) ^ (ZMod.cast (((nicoteraScaleUnit p n) ^ α : (ZMod (p ^ n))ˣ) :
                ZMod (p ^ n)) : ℤ) := by rw [← hf_comm_eq]
      rw [hconj]
      exact zpow_mem hf_mem_B _
    have hright_mem_C : (x0 ^ α)⁻¹ * φ (x0 ^ α) ∈ Subgroup.zpowers c := by
      rw [← SetLike.mem_coe, ← hV]
      exact ⟨α, rfl⟩
    have hprod : g⁻¹ * φ g =
        ((x0 ^ α)⁻¹ * (f⁻¹ * φ f) * x0 ^ α) * ((x0 ^ α)⁻¹ * φ (x0 ^ α)) := by
      conv_lhs => rw [hg_eq]
      simp only [map_mul, mul_inv_rev]
      group
    rw [hprod]
    exact mul_mem (Subgroup.mem_sup_left hleft_mem_B) (Subgroup.mem_sup_right hright_mem_C)

end NicoteraGroup

/-! ### 2. Theorem A and Problem 3 Witness (`main.tex:128–130, 185, 204`) -/

/-- The trivial group `PUnit` satisfies `HasTwistedUnitSubgroupProperty`. -/
theorem hasTwistedUnitSubgroupProperty_punit : HasTwistedUnitSubgroupProperty PUnit :=
  hasTwistedUnitSubgroupProperty_of_isMulCommutative PUnit

/-- The trivial group `PUnit` is a `p`-group for every `p : ℕ`. -/
theorem isPGroup_punit (p : ℕ) : IsPGroup p PUnit :=
  fun _ ↦ ⟨0, Subsingleton.elim _ _⟩

/-- The trivial group `PUnit` has nilpotency class `0`. -/
theorem nilpotencyClass_punit : Group.nilpotencyClass PUnit = 0 := by
  apply Nat.eq_zero_of_le_zero
  rw [← Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le]
  exact Subsingleton.elim _ _

/-- `Multiplicative (ZMod p)` has nilpotency class `1` for any prime `p`. -/
theorem nilpotencyClass_multiplicative_zmod_prime (p : ℕ) [Fact p.Prime] :
    Group.nilpotencyClass (Multiplicative (ZMod p)) = 1 := by
  have hp : p.Prime := Fact.out
  have hle : Group.nilpotencyClass (Multiplicative (ZMod p)) ≤ 1 :=
    CommGroup.nilpotencyClass_le_one
  have hne0 : Group.nilpotencyClass (Multiplicative (ZMod p)) ≠ 0 := by
    intro h0
    have hbot : (⊤ : Subgroup (Multiplicative (ZMod p))) = ⊥ := by
      simpa using (Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.mpr h0.le)
    have h1 : Multiplicative.ofAdd (1 : ZMod p) ∈ (⊥ : Subgroup (Multiplicative (ZMod p))) := by
      rw [← hbot]
      trivial
    rw [Subgroup.mem_bot] at h1
    have hz : (1 : ZMod p) = 0 := Multiplicative.ofAdd.injective h1
    have : Fact (1 < p) := ⟨hp.one_lt⟩
    have hval := congrArg ZMod.val hz
    rw [ZMod.val_one, ZMod.val_zero] at hval
    exact one_ne_zero hval
  omega

/-- `Multiplicative (ZMod p)` is a `p`-group for every `p : ℕ`. -/
theorem isPGroup_multiplicative_zmod (p : ℕ) :
    IsPGroup p (Multiplicative (ZMod p)) :=
  IsPGroup.of_card (by rw [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod, pow_one])

/-- `Multiplicative (ZMod p)` satisfies `HasTwistedUnitSubgroupProperty` for any prime `p`. -/
theorem hasTwistedUnitSubgroupProperty_multiplicative_zmod_prime (p : ℕ) [Fact p.Prime] :
    HasTwistedUnitSubgroupProperty (Multiplicative (ZMod p)) :=
  hasTwistedUnitSubgroupProperty_of_isMulCommutative (Multiplicative (ZMod p))

/-- **Theorem A (odd-prime version, `main.tex:185`)**: for every odd prime `p` and every
`n : ℕ`, there exists a finite `p`-group `G` that is nilpotent of exact class `n` and satisfies
`HasTwistedUnitSubgroupProperty G`. -/
theorem theorem_A_odd_prime (p n : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ (G : Type) (_ : Group G), Finite G ∧ IsPGroup p G ∧ Group.IsNilpotent G ∧
      Group.nilpotencyClass G = n ∧ HasTwistedUnitSubgroupProperty G := by
  rcases n with _ | _ | k
  · exact ⟨PUnit, inferInstance, inferInstance, isPGroup_punit p, inferInstance,
      nilpotencyClass_punit, hasTwistedUnitSubgroupProperty_punit⟩
  · exact ⟨Multiplicative (ZMod p), inferInstance, inferInstance,
      isPGroup_multiplicative_zmod p, inferInstance,
      nilpotencyClass_multiplicative_zmod_prime p,
      hasTwistedUnitSubgroupProperty_multiplicative_zmod_prime p⟩
  · exact ⟨NicoteraGroup p (k + 2) hp2 (by omega), inferInstance, inferInstance,
      NicoteraGroup.isPGroup p (k + 2) hp2 (by omega), inferInstance,
      NicoteraGroup.nilpotencyClass_eq p (k + 2) hp2 (by omega),
      NicoteraGroup.hasTwistedUnitSubgroupProperty p (k + 2) hp2 (by omega)⟩

/-- **Theorem A (`main.tex:128–130`)**: for every `n : ℕ`, there exists a prime `p` and a finite
`p`-group `G` that is nilpotent of exact class `n` and satisfies
`HasTwistedUnitSubgroupProperty G`. -/
theorem theorem_A (n : ℕ) :
    ∃ (p : ℕ) (G : Type) (_ : Group G), p.Prime ∧ Finite G ∧ IsPGroup p G ∧
      Group.IsNilpotent G ∧ Group.nilpotencyClass G = n ∧ HasTwistedUnitSubgroupProperty G := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  obtain ⟨G, hG, hfin, hpg, hnilp, hclass, htw⟩ := theorem_A_odd_prime 3 n (by decide)
  exact ⟨3, G, hG, Fact.out, hfin, hpg, hnilp, hclass, htw⟩

/-- **Problem 3 counterexample (`main.tex:204`)**: for every odd prime `p`, `NicoteraGroup p 2`
is a finite `p`-group of nilpotency class `2` that is abelian-by-(cyclic of order `p`) and
satisfies `HasTwistedUnitSubgroupProperty`. -/
theorem nicoteraGroup_two_problem3_witness (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    Finite (NicoteraGroup p 2 hp2 le_rfl) ∧
      IsPGroup p (NicoteraGroup p 2 hp2 le_rfl) ∧
      Group.nilpotencyClass (NicoteraGroup p 2 hp2 le_rfl) = 2 ∧
      IsMulCommutative (NicoteraGroup.baseSubgroup p 2 hp2 le_rfl) ∧
      IsCyclic (NicoteraGroup p 2 hp2 le_rfl ⧸ NicoteraGroup.baseSubgroup p 2 hp2 le_rfl) ∧
      Nat.card (NicoteraGroup p 2 hp2 le_rfl ⧸ NicoteraGroup.baseSubgroup p 2 hp2 le_rfl) = p ∧
      HasTwistedUnitSubgroupProperty (NicoteraGroup p 2 hp2 le_rfl) := by
  refine ⟨inferInstance, NicoteraGroup.isPGroup p 2 hp2 le_rfl,
    NicoteraGroup.nilpotencyClass_eq p 2 hp2 le_rfl, inferInstance, inferInstance, ?_,
    NicoteraGroup.hasTwistedUnitSubgroupProperty p 2 hp2 le_rfl⟩
  rw [Nat.card_congr (NicoteraGroup.quotient_baseSubgroup_mulEquiv p 2 hp2 le_rfl).toEquiv,
    Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
  simp

/-! ### 3. Corollary: Infinite Non-Nilpotent Group (`main.tex:187–202`) -/

/-- The `n`-th odd prime (starting from `3` at `n = 0`), defined as `Nat.nth Nat.Prime (n + 1)`.
-/
noncomputable def nthOddPrime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n + 1)

/-- Definitional unfolding of `nthOddPrime`. -/
theorem nthOddPrime_def (n : ℕ) : nthOddPrime n = Nat.nth Nat.Prime (n + 1) := by rfl

/-- `nthOddPrime n` is prime for every `n : ℕ`. -/
theorem nthOddPrime_prime (n : ℕ) : (nthOddPrime n).Prime :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime (n + 1)

/-- `nthOddPrime` is strictly monotone on `ℕ`. -/
theorem nthOddPrime_strictMono : StrictMono nthOddPrime :=
  (Nat.nth_strictMono Nat.infinite_setOfPred_prime).comp fun _ _ h ↦ Nat.add_lt_add_right h 1

/-- `nthOddPrime n` is odd (`nthOddPrime n ≠ 2`) for every `n : ℕ`. -/
theorem nthOddPrime_ne_two (n : ℕ) : nthOddPrime n ≠ 2 := by
  have h0_prime : (Nat.nth Nat.Prime 0).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime 0
  have h0_lt : Nat.nth Nat.Prime 0 < nthOddPrime n :=
    Nat.nth_strictMono Nat.infinite_setOfPred_prime (Nat.succ_pos n)
  have h2_lt : 2 < nthOddPrime n := lt_of_le_of_lt h0_prime.two_le h0_lt
  exact h2_lt.ne'

/-- Distinct indices yield distinct odd primes: `m ≠ n → nthOddPrime m ≠ nthOddPrime n`. -/
theorem nthOddPrime_ne {m n : ℕ} (h : m ≠ n) : nthOddPrime m ≠ nthOddPrime n :=
  nthOddPrime_strictMono.injective.ne h

/-- The `n`-th finite odd-prime `p`-group factor `G(n + 2, p_n)` in `NicoteraInfiniteGroup`. -/
abbrev NicoteraCoordGroup (n : ℕ) : Type :=
  @NicoteraGroup (nthOddPrime n) (n + 2) ⟨nthOddPrime_prime n⟩ (nthOddPrime_ne_two n)
    (Nat.le_add_left 2 n)

/-- Restricted direct product of `NicoteraGroup (nthOddPrime n) (n + 2)` over `n : ℕ`, built on
`TauCeti.RestrictedProductGroup` with trivial reference subgroups `⊥` (`main.tex:187–202`). -/
abbrev NicoteraInfiniteGroup : Type :=
  TauCeti.RestrictedProductGroup (fun n : ℕ ↦ (⊥ : Subgroup (NicoteraCoordGroup n)))

namespace NicoteraInfiniteGroup

/-- Canonical coordinate inclusion of the `n`-th factor `NicoteraCoordGroup n` into
`NicoteraInfiniteGroup`, via `RestrictedProduct.mulSingleMonoidHom`. -/
noncomputable abbrev factorIncl (n : ℕ) : NicoteraCoordGroup n →* NicoteraInfiniteGroup :=
  RestrictedProduct.mulSingleMonoidHom
    (fun k : ℕ ↦ (⊥ : Subgroup (NicoteraCoordGroup k))) n

/-- The `n`-th coordinate factor subgroup `(factorIncl n).range` inside
`NicoteraInfiniteGroup`. -/
noncomputable def factorSubgroup (n : ℕ) : Subgroup NicoteraInfiniteGroup :=
  (factorIncl n).range

/-- Definitional unfolding of `factorSubgroup`. -/
theorem factorSubgroup_def (n : ℕ) :
    factorSubgroup n = (factorIncl n).range := by rfl

/-- An element `g : NicoteraInfiniteGroup` lies in `factorSubgroup n` iff all coordinates
`m ≠ n` are trivial. -/
theorem mem_factorSubgroup_iff {n : ℕ} (g : NicoteraInfiniteGroup) :
    g ∈ factorSubgroup n ↔ ∀ m : ℕ, m ≠ n → g m = 1 := by
  rw [factorSubgroup_def, MonoidHom.mem_range]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, rfl⟩ m hm
    exact RestrictedProduct.mulSingle_eq_of_ne _ y hm
  · intro h
    refine ⟨g n, RestrictedProduct.ext _ _ fun m ↦ ?_⟩
    by_cases hmn : m = n
    · subst hmn
      exact RestrictedProduct.mulSingle_eq_same _ m (g m)
    · rw [RestrictedProduct.mulSingleMonoidHom_apply,
        RestrictedProduct.mulSingle_eq_of_ne _ (g n) hmn, h m hmn]

/-- The `n`-th coordinate subgroup `factorSubgroup n` equals the `(nthOddPrime n)`-torsion
subset `{g | ∃ k : ℕ, g ^ ((nthOddPrime n) ^ k) = 1}`, making it characteristic in
`NicoteraInfiniteGroup`. -/
theorem factorSubgroup_eq_setOf_exists_pow (n : ℕ) :
    (factorSubgroup n : Set NicoteraInfiniteGroup) =
      {g : NicoteraInfiniteGroup | ∃ k : ℕ, g ^ ((nthOddPrime n) ^ k) = 1} := by
  ext g
  rw [SetLike.mem_coe, mem_factorSubgroup_iff, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ?_, fun ⟨k, hk⟩ m hmn ↦ ?_⟩
  · have : Fact (nthOddPrime n).Prime := ⟨nthOddPrime_prime n⟩
    have hcard := NicoteraGroup.nat_card (nthOddPrime n) (n + 2) (nthOddPrime_ne_two n) (by omega)
    refine ⟨3 * (n + 2) - 1, ?_⟩
    have hy : (g n) ^ ((nthOddPrime n) ^ (3 * (n + 2) - 1)) = 1 := by
      rw [← hcard]
      exact pow_card_eq_one'
    refine RestrictedProduct.ext _ _ fun m ↦ ?_
    simp only [RestrictedProduct.pow_apply, RestrictedProduct.one_apply]
    by_cases hmn : m = n
    · subst hmn; exact hy
    · rw [h m hmn, one_pow]
  · have : Fact (nthOddPrime n).Prime := ⟨nthOddPrime_prime n⟩
    have : Fact (nthOddPrime m).Prime := ⟨nthOddPrime_prime m⟩
    have h1 : (g m) ^ ((nthOddPrime n) ^ k) = 1 := by
      have hm := congrArg (fun z : NicoteraInfiniteGroup ↦ z m) hk
      simpa [RestrictedProduct.pow_apply] using hm
    have h2 : (g m) ^ ((nthOddPrime m) ^ (3 * (m + 2) - 1)) = 1 := by
      rw [← NicoteraGroup.nat_card (nthOddPrime m) (m + 2) (nthOddPrime_ne_two m) (by omega)]
      exact pow_card_eq_one'
    have hcop :
        Nat.Coprime ((nthOddPrime n) ^ k) ((nthOddPrime m) ^ (3 * (m + 2) - 1)) := by
      refine Nat.Coprime.pow k (3 * (m + 2) - 1) ?_
      exact (Nat.coprime_primes (nthOddPrime_prime n) (nthOddPrime_prime m)).mpr
        (nthOddPrime_ne hmn.symm)
    have hdvd1 : orderOf (g m) ∣ (nthOddPrime n) ^ k := orderOf_dvd_of_pow_eq_one h1
    have hdvd2 : orderOf (g m) ∣ (nthOddPrime m) ^ (3 * (m + 2) - 1) :=
      orderOf_dvd_of_pow_eq_one h2
    have hdvd_gcd :
        orderOf (g m) ∣ Nat.gcd ((nthOddPrime n) ^ k) ((nthOddPrime m) ^ (3 * (m + 2) - 1)) :=
      Nat.dvd_gcd hdvd1 hdvd2
    rw [hcop.gcd_eq_one, Nat.dvd_one] at hdvd_gcd
    exact orderOf_eq_one_iff.mp hdvd_gcd

/-- Every automorphism `φ` of `NicoteraInfiniteGroup` preserves `factorSubgroup n`. -/
theorem apply_mem_factorSubgroup_iff (φ : MulAut NicoteraInfiniteGroup) {n : ℕ}
    {g : NicoteraInfiniteGroup} :
    φ g ∈ factorSubgroup n ↔ g ∈ factorSubgroup n := by
  rw [← SetLike.mem_coe, ← SetLike.mem_coe, factorSubgroup_eq_setOf_exists_pow n]
  simp only [Set.mem_ofPred_eq]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨k, ?_⟩⟩
  · apply φ.injective
    rw [map_pow, hk, map_one]
  · rw [← map_pow, hk, map_one]

/-- Every automorphism `φ` of `NicoteraInfiniteGroup` satisfies
`(factorSubgroup n).map φ.toMonoidHom = factorSubgroup n`. -/
theorem factorSubgroup_map_aut (φ : MulAut NicoteraInfiniteGroup) (n : ℕ) :
    (factorSubgroup n).map φ.toMonoidHom = factorSubgroup n := by
  ext g
  rw [Subgroup.mem_map]
  refine ⟨?_, ?_⟩
  · rintro ⟨h, hh, rfl⟩
    exact (apply_mem_factorSubgroup_iff φ).mpr hh
  · intro hg
    refine ⟨φ.symm g, ?_, MulEquiv.apply_symm_apply φ g⟩
    rw [← apply_mem_factorSubgroup_iff φ, MulEquiv.apply_symm_apply]
    exact hg

/-- Restricted automorphism `φ_n ∈ MulAut (NicoteraGroup (nthOddPrime n) (n + 2))` induced by
an automorphism `φ : MulAut NicoteraInfiniteGroup` on the `n`-th coordinate subgroup. -/
noncomputable def restrictAut (φ : MulAut NicoteraInfiniteGroup) (n : ℕ) :
    MulAut (NicoteraCoordGroup n) where
  toFun y := (φ (factorIncl n y)) n
  invFun y := (φ.symm (factorIncl n y)) n
  left_inv y := by
    have hmem : φ (factorIncl n y) ∈ factorSubgroup n :=
      (apply_mem_factorSubgroup_iff φ).mpr ⟨y, rfl⟩
    have hback : factorIncl n ((φ (factorIncl n y)) n) = φ (factorIncl n y) := by
      refine RestrictedProduct.ext _ _ fun m ↦ ?_
      by_cases hmn : m = n
      · subst hmn
        exact RestrictedProduct.mulSingle_eq_same _ m _
      · rw [RestrictedProduct.mulSingleMonoidHom_apply,
          RestrictedProduct.mulSingle_eq_of_ne _ _ hmn, (mem_factorSubgroup_iff _).mp hmem m hmn]
    dsimp only
    rw [hback, MulEquiv.symm_apply_apply]
    exact RestrictedProduct.mulSingle_eq_same _ n y
  right_inv y := by
    have hmem : φ.symm (factorIncl n y) ∈ factorSubgroup n := by
      rw [← apply_mem_factorSubgroup_iff φ, MulEquiv.apply_symm_apply]
      exact ⟨y, rfl⟩
    have hback : factorIncl n ((φ.symm (factorIncl n y)) n) = φ.symm (factorIncl n y) := by
      refine RestrictedProduct.ext _ _ fun m ↦ ?_
      by_cases hmn : m = n
      · subst hmn
        exact RestrictedProduct.mulSingle_eq_same _ m _
      · rw [RestrictedProduct.mulSingleMonoidHom_apply,
          RestrictedProduct.mulSingle_eq_of_ne _ _ hmn, (mem_factorSubgroup_iff _).mp hmem m hmn]
    dsimp only
    rw [hback, MulEquiv.apply_symm_apply]
    exact RestrictedProduct.mulSingle_eq_same _ n y
  map_mul' y₁ y₂ := by
    rw [map_mul, map_mul, RestrictedProduct.mul_apply]

/-- Intertwining property between `factorIncl n` and `restrictAut φ n`. -/
theorem factorIncl_restrictAut (φ : MulAut NicoteraInfiniteGroup) (n : ℕ)
    (y : NicoteraCoordGroup n) :
    factorIncl n (restrictAut φ n y) = φ (factorIncl n y) := by
  have hmem : φ (factorIncl n y) ∈ factorSubgroup n :=
    (apply_mem_factorSubgroup_iff φ).mpr ⟨y, rfl⟩
  refine RestrictedProduct.ext _ _ fun m ↦ ?_
  by_cases hmn : m = n
  · subst hmn
    exact RestrictedProduct.mulSingle_eq_same _ m _
  · rw [RestrictedProduct.mulSingleMonoidHom_apply,
      RestrictedProduct.mulSingle_eq_of_ne _ _ hmn, (mem_factorSubgroup_iff _).mp hmem m hmn]

private lemma apply_val_eq_one_of_val_eq_one (φ : MulAut NicoteraInfiniteGroup) (m : ℕ)
    (s : Finset ℕ) :
    ∀ h : NicoteraInfiniteGroup, h m = 1 → (∀ k : ℕ, h k ≠ 1 → k ∈ s) →
      (φ h) m = 1 := by
  induction s using Finset.induction_on with
  | empty =>
    intro h _ hsupp
    have h1 : h = 1 := RestrictedProduct.ext _ _ fun k ↦ by
      by_contra hne
      exact Finset.notMem_empty k (hsupp k hne)
    rw [h1, map_one, RestrictedProduct.one_apply]
  | @insert k s hks ih =>
    intro h hm hsupp
    by_cases hkm : k = m
    · apply ih h hm
      intro j hj
      have hj_mem := hsupp j hj
      rw [Finset.mem_insert] at hj_mem
      rcases hj_mem with rfl | hjs
      · exact absurd (hkm ▸ hm) hj
      · exact hjs
    · set h' : NicoteraInfiniteGroup := (factorIncl k (h k))⁻¹ * h
      have hsplit : h = factorIncl k (h k) * h' := (mul_inv_cancel_left _ h).symm
      have h'm : h' m = 1 := by
        simp [h', RestrictedProduct.mulSingle_eq_of_ne _ (h k) (Ne.symm hkm), hm]
      have h'supp : ∀ j : ℕ, h' j ≠ 1 → j ∈ s := by
        intro j hj
        by_cases hjk : j = k
        · subst hjk
          simp [h'] at hj
        · have hj' : h j ≠ 1 := by
            simpa [h', RestrictedProduct.mulSingle_eq_of_ne _ (h k) hjk] using hj
          have hj_mem := hsupp j hj'
          rw [Finset.mem_insert] at hj_mem
          rcases hj_mem with rfl | hjs
          · exact absurd rfl hjk
          · exact hjs
      have hφh' : (φ h') m = 1 := ih h' h'm h'supp
      have hφk : (φ (factorIncl k (h k))) m = 1 := by
        have hmem : φ (factorIncl k (h k)) ∈ factorSubgroup k :=
          (apply_mem_factorSubgroup_iff φ).mpr ⟨h k, rfl⟩
        exact (mem_factorSubgroup_iff _).mp hmem m (Ne.symm hkm)
      rw [hsplit, map_mul, RestrictedProduct.mul_apply, hφk, hφh', mul_one]

/-- Every automorphism `φ` of `NicoteraInfiniteGroup` acts coordinatewise via `restrictAut φ n`.
-/
theorem apply_val_eq_restrictAut (φ : MulAut NicoteraInfiniteGroup) (g : NicoteraInfiniteGroup)
    (n : ℕ) :
    (φ g) n = restrictAut φ n (g n) := by
  classical
  set g' : NicoteraInfiniteGroup := (factorIncl n (g n))⁻¹ * g
  have hsplit : g = factorIncl n (g n) * g' := (mul_inv_cancel_left _ g).symm
  have hg'_fin : {k : ℕ | g' k ≠ 1}.Finite := by
    simpa [Set.mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_bot] using
      Filter.eventually_cofinite.mp g'.eventually
  have hφg' : (φ g') n = 1 := by
    refine apply_val_eq_one_of_val_eq_one φ n hg'_fin.toFinset g'
      (by simp [g']) fun k hk ↦ ?_
    exact hg'_fin.mem_toFinset.mpr hk
  conv_lhs => rw [hsplit, map_mul]
  rw [RestrictedProduct.mul_apply, hφg', mul_one]
  rfl

end NicoteraInfiniteGroup

/-- `NicoteraInfiniteGroup` is infinite (`main.tex:187–191`). -/
theorem infinite_nicoteraInfiniteGroup : Infinite NicoteraInfiniteGroup := by
  refine Infinite.of_injective (fun n : ℕ ↦
    NicoteraInfiniteGroup.factorIncl n
      (@NicoteraGroup.a (nthOddPrime n) (n + 2) ⟨nthOddPrime_prime n⟩ (nthOddPrime_ne_two n)
        (Nat.le_add_left 2 n))) ?_
  intro m n hmn
  by_contra hne
  have hm := congrArg (fun g : NicoteraInfiniteGroup ↦ g m) hmn
  simp only [NicoteraInfiniteGroup.factorIncl, RestrictedProduct.mulSingleMonoidHom_apply,
    RestrictedProduct.coe_mulSingle_apply, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne hne] at hm
  have : Fact (nthOddPrime m).Prime := ⟨nthOddPrime_prime m⟩
  have ha_ord := NicoteraGroup.orderOf_a (nthOddPrime m) (m + 2) (nthOddPrime_ne_two m) (by omega)
  rw [hm, orderOf_one] at ha_ord
  have hgt : 1 < (nthOddPrime m) ^ (m + 2) :=
    one_lt_pow₀ (nthOddPrime_prime m).one_lt (by omega)
  omega

/-- `NicoteraInfiniteGroup` is not nilpotent (`main.tex:188–191`). -/
theorem not_isNilpotent_nicoteraInfiniteGroup : ¬ Group.IsNilpotent NicoteraInfiniteGroup := by
  intro hnilp
  set c : ℕ := Group.nilpotencyClass NicoteraInfiniteGroup
  have : Fact (nthOddPrime (c + 1)).Prime := ⟨nthOddPrime_prime (c + 1)⟩
  have hinj : Function.Injective (NicoteraInfiniteGroup.factorIncl (c + 1)) :=
    RestrictedProduct.mulSingle_injective _ (c + 1)
  let e := MonoidHom.ofInjective hinj
  have hle_sub : Group.nilpotencyClass (NicoteraInfiniteGroup.factorSubgroup (c + 1)) ≤ c :=
    Subgroup.nilpotencyClass_le (NicoteraInfiniteGroup.factorSubgroup (c + 1))
  have hle_fac :
      Group.nilpotencyClass (NicoteraCoordGroup (c + 1)) ≤
        Group.nilpotencyClass (NicoteraInfiniteGroup.factorSubgroup (c + 1)) := by
    have : Group.IsNilpotent (NicoteraInfiniteGroup.factorSubgroup (c + 1)) :=
      inferInstance
    exact Group.nilpotencyClass_le_of_surjective e.symm.toMonoidHom e.symm.surjective
  have hclass : Group.nilpotencyClass (NicoteraCoordGroup (c + 1)) = c + 3 := by
    simpa [add_assoc] using NicoteraGroup.nilpotencyClass_eq (nthOddPrime (c + 1))
      ((c + 1) + 2) (nthOddPrime_ne_two (c + 1)) (Nat.le_add_left 2 (c + 1))
  omega

private lemma mem_iSup_map_factorIncl_of_forall
    {H : ∀ n : ℕ, Subgroup (NicoteraCoordGroup n)} (s : Finset ℕ) :
    ∀ y : NicoteraInfiniteGroup, (∀ k : ℕ, y k ≠ 1 → k ∈ s) →
      (∀ n : ℕ, y n ∈ H n) →
      y ∈ ⨆ n : ℕ, (H n).map (NicoteraInfiniteGroup.factorIncl n) := by
  induction s using Finset.induction_on with
  | empty =>
    intro y hsupp _
    have hy1 : y = 1 := RestrictedProduct.ext _ _ fun k ↦ by
      by_contra hne
      exact Finset.notMem_empty k (hsupp k hne)
    rw [hy1]
    exact one_mem _
  | @insert k s hks ih =>
    intro y hsupp hyH
    set y' : NicoteraInfiniteGroup := (NicoteraInfiniteGroup.factorIncl k (y k))⁻¹ * y
    have hsplit : y = NicoteraInfiniteGroup.factorIncl k (y k) * y' :=
      (mul_inv_cancel_left _ y).symm
    have hy'_supp : ∀ j : ℕ, y' j ≠ 1 → j ∈ s := by
      intro j hj
      by_cases hjk : j = k
      · subst hjk
        simp [y'] at hj
      · have hj' : y j ≠ 1 := by
          simpa [y', RestrictedProduct.mulSingle_eq_of_ne _ (y k) hjk] using hj
        have hj_mem := hsupp j hj'
        rw [Finset.mem_insert] at hj_mem
        rcases hj_mem with rfl | hjs
        · exact absurd rfl hjk
        · exact hjs
    have hy'_H : ∀ n : ℕ, y' n ∈ H n := by
      intro n
      by_cases hnk : n = k
      · subst hnk
        simp [y', one_mem]
      · simpa [y', RestrictedProduct.mulSingle_eq_of_ne _ (y k) hnk] using hyH n
    have hleft_mem :
        NicoteraInfiniteGroup.factorIncl k (y k) ∈
          ⨆ n : ℕ, (H n).map (NicoteraInfiniteGroup.factorIncl n) := by
      refine Subgroup.mem_iSup_of_mem k ?_
      exact ⟨y k, hyH k, rfl⟩
    rw [hsplit]
    exact mul_mem hleft_mem (ih y' hy'_supp hy'_H)

/-- Explicit description of `[G, φ]` in `NicoteraInfiniteGroup` (`main.tex:191–201`):
`twistedUnitClass φ.toMonoidHom` equals the subgroup generated by the images of `[P_n, φ_n]`
under `factorIncl n`. -/
theorem twistedUnitClass_nicoteraInfiniteGroup_eq_iSup (φ : MulAut NicoteraInfiniteGroup) :
    twistedUnitClass φ.toMonoidHom =
      ((⨆ n : ℕ,
        (((hasTwistedUnitSubgroupProperty_iff (NicoteraCoordGroup n)).mp
          (@NicoteraGroup.hasTwistedUnitSubgroupProperty (nthOddPrime n) (n + 2)
            ⟨nthOddPrime_prime n⟩ (nthOddPrime_ne_two n) (Nat.le_add_left 2 n))
          (NicoteraInfiniteGroup.restrictAut φ n)).toSubgroup.map
          (NicoteraInfiniteGroup.factorIncl n)) : Subgroup NicoteraInfiniteGroup) :
        Set NicoteraInfiniteGroup) := by
  classical
  let H : ∀ n : ℕ, Subgroup (NicoteraCoordGroup n) := fun n ↦
    ((hasTwistedUnitSubgroupProperty_iff (NicoteraCoordGroup n)).mp
      (@NicoteraGroup.hasTwistedUnitSubgroupProperty (nthOddPrime n) (n + 2)
        ⟨nthOddPrime_prime n⟩ (nthOddPrime_ne_two n) (Nat.le_add_left 2 n))
      (NicoteraInfiniteGroup.restrictAut φ n)).toSubgroup
  ext y
  rw [SetLike.mem_coe, mem_twistedUnitClass_iff, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨g, rfl⟩
    have hfin : {k : ℕ | (g⁻¹ * φ g) k ≠ 1}.Finite := by
      simpa [Set.mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_bot] using
        Filter.eventually_cofinite.mp (g⁻¹ * φ g).eventually
    refine mem_iSup_map_factorIncl_of_forall (H := H) hfin.toFinset (g⁻¹ * φ g)
      (fun k hk ↦ hfin.mem_toFinset.mpr hk) fun n ↦ ?_
    dsimp only [H]
    rw [IsTwistedUnitSubgroup.mem_toSubgroup, mem_twistedUnitClass_iff, MulEquiv.coe_toMonoidHom]
    refine ⟨g n, ?_⟩
    rw [RestrictedProduct.mul_apply, RestrictedProduct.inv_apply,
      NicoteraInfiniteGroup.apply_val_eq_restrictAut]
  · intro hy
    let P : Subgroup NicoteraInfiniteGroup :=
      { carrier := {w | ∀ n : ℕ, w n ∈ H n}
        one_mem' := fun n ↦ one_mem (H n)
        mul_mem' := fun hw₁ hw₂ n ↦ mul_mem (hw₁ n) (hw₂ n)
        inv_mem' := fun hw n ↦ inv_mem (hw n) }
    have hsup_le : (⨆ n : ℕ, (H n).map (NicoteraInfiniteGroup.factorIncl n)) ≤ P := by
      refine iSup_le fun n ↦ ?_
      rintro _ ⟨z, hz, rfl⟩ m
      by_cases hmn : m = n
      · subst hmn
        simpa [RestrictedProduct.mulSingle_eq_same] using hz
      · rw [RestrictedProduct.mulSingleMonoidHom_apply,
          RestrictedProduct.mulSingle_eq_of_ne _ z hmn]
        exact one_mem (H m)
    have hy_H : ∀ n : ℕ, y n ∈ H n := hsup_le hy
    have hy_tw : ∀ n : ℕ, ∃ z, z⁻¹ * NicoteraInfiniteGroup.restrictAut φ n z = y n := by
      intro n
      have hmem : y n ∈ H n := hy_H n
      dsimp only [H] at hmem
      rw [IsTwistedUnitSubgroup.mem_toSubgroup, mem_twistedUnitClass_iff,
        MulEquiv.coe_toMonoidHom] at hmem
      exact hmem
    choose z hz using hy_tw
    have hy_fin : {k : ℕ | y k ≠ 1}.Finite := by
      simpa [Set.mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_bot] using
        Filter.eventually_cofinite.mp y.eventually
    set s : Finset ℕ := hy_fin.toFinset
    let g_fun : (n : ℕ) → NicoteraCoordGroup n := fun n ↦ if n ∈ s then z n else 1
    have hg_supp :
        {n : ℕ | g_fun n ∉ ((⊥ : Subgroup (NicoteraCoordGroup n)) : Set _)}.Finite := by
      refine s.finite_toSet.subset fun n hn ↦ ?_
      simp only [Set.mem_ofPred_eq, SetLike.mem_coe, Subgroup.mem_bot, g_fun] at hn
      split_ifs at hn with hns
      · exact hns
      · exact absurd rfl hn
    let g : NicoteraInfiniteGroup :=
      RestrictedProduct.mk g_fun (Filter.eventually_cofinite.mpr hg_supp)
    refine ⟨g, RestrictedProduct.ext _ _ fun n ↦ ?_⟩
    rw [RestrictedProduct.mul_apply, RestrictedProduct.inv_apply,
      NicoteraInfiniteGroup.apply_val_eq_restrictAut]
    by_cases hns : n ∈ s
    · simpa [g, g_fun, hns] using hz n
    · have hy1 : y n = 1 := by
        by_contra hne
        exact hns (hy_fin.mem_toFinset.mpr hne)
      simp [g, g_fun, hns, hy1]

/-- `NicoteraInfiniteGroup` satisfies `HasTwistedUnitSubgroupProperty` (`main.tex:188–202`). -/
theorem hasTwistedUnitSubgroupProperty_nicoteraInfiniteGroup :
    HasTwistedUnitSubgroupProperty NicoteraInfiniteGroup := by
  rw [hasTwistedUnitSubgroupProperty_iff]
  intro φ
  rw [isTwistedUnitSubgroup_def]
  exact ⟨_, (twistedUnitClass_nicoteraInfiniteGroup_eq_iSup φ).symm⟩

/-- **Corollary (`main.tex:187–202`)**: there exists an infinite non-nilpotent group `G`
satisfying `HasTwistedUnitSubgroupProperty G`. -/
theorem corollary_infinite_nonNilpotent :
    ∃ (G : Type) (_ : Group G),
      Infinite G ∧ ¬ Group.IsNilpotent G ∧ HasTwistedUnitSubgroupProperty G :=
  ⟨NicoteraInfiniteGroup, inferInstance, infinite_nicoteraInfiniteGroup,
    not_isNilpotent_nicoteraInfiniteGroup, hasTwistedUnitSubgroupProperty_nicoteraInfiniteGroup⟩

end Papers.arxiv_2405_08433

