module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai-Silviu Lazorec, "Element orders in
   extraspecial groups", arXiv:2405.04141, https://arxiv.org/abs/2405.04141. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2405_04141.OddHeisenbergFactorExchange

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Iterated Odd-Prime Factor-Exchange Isomorphism

Formalizes the inductive factor-exchange isomorphism
$He_p^{\\circ n} \\circ C_{p^2} \\simeq_* M_{p^3}^{\\circ n} \\circ C_{p^2}$ for odd prime $p$
    and $n \\ge 1$
(`main.tex` Section 2, line 127).
-/

public section

namespace Papers.arxiv_2405_04141

open Subgroup
open scoped commutatorElement

private lemma eq_map_inr_zpowers_of_natCard_eq_prime {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G]
    (θ : ↥(Subgroup.center G) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))))
    (K : Subgroup (Group.CentralProduct (le_refl (Subgroup.center G))
      (by rw [Subgroup.center_eq_top]; exact le_top) θ))
    (hK_center : K ≤ Subgroup.center _) (hK_card : Nat.card K = p) :
    K = (Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))).map
      (Group.CentralProduct.inr (le_refl (Subgroup.center G))
        (by rw [Subgroup.center_eq_top]; exact le_top) θ) := by
  have hp : p.Prime := Fact.out
  have hZ_p2 : Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))) ≤
      Subgroup.center (Multiplicative (ZMod (p ^ 2))) :=
          by rw [Subgroup.center_eq_top]; exact le_top
  let inl := Group.CentralProduct.inl (le_refl (Subgroup.center G)) hZ_p2 θ
  let inr := Group.CentralProduct.inr (le_refl (Subgroup.center G)) hZ_p2 θ
  have hK_le_inr : K ≤ inr.range := by
    intro q hq
    obtain ⟨⟨x, c⟩, rfl⟩ := Group.CentralProduct.mkHom_surjective (le_refl _) hZ_p2 θ q
    rw [mkHom_eq_inl_mul_inr] at hq ⊢
    have hxZ : x ∈ Subgroup.center G := by
      rw [Subgroup.mem_center_iff]; intro y
      apply Group.CentralProduct.inl_injective (le_refl _) hZ_p2 θ; rw [map_mul, map_mul]
      have hcomm1 := Subgroup.mem_center_iff.mp (hK_center hq) (inl y)
      have hcomm2 := (Group.CentralProduct.commute_inl_inr (le_refl _) hZ_p2 θ y c).eq
      calc inl y * inl x = (inl y * (inl x * inr c)) * (inr c)⁻¹ := by
              rw [← mul_assoc, mul_inv_cancel_right]
        _ = ((inl x * inr c) * inl y) * (inr c)⁻¹ := by rw [hcomm1]
        _ = inl x * ((inr c * inl y) * (inr c)⁻¹) := by simp only [mul_assoc]
        _ = inl x * ((inl y * inr c) * (inr c)⁻¹) := by rw [hcomm2]
        _ = inl x * inl y := by rw [mul_inv_cancel_right]
    have hinx : inl x = inr ((θ ⟨x, hxZ⟩ : Subgroup.zpowers _) : Multiplicative (ZMod (p ^ 2))) :=
      Group.CentralProduct.inl_coe_eq_inr_theta (le_refl _) hZ_p2 θ ⟨x, hxZ⟩
    rw [hinx, ← map_mul]; exact MonoidHom.mem_range.mpr ⟨_, rfl⟩
  let K₀ : Subgroup (Multiplicative (ZMod (p ^ 2))) := K.comap inr
  have hK₀_map : K₀.map inr = K := Subgroup.map_comap_eq_self hK_le_inr
  have hK₀_card : Nat.card K₀ = p :=
    (natCard_eq_of_equiv (K₀.equivMapOfInjective inr
      (Group.CentralProduct.inr_injective _ hZ_p2 θ)).toEquiv).trans (by rw [hK₀_map, hK_card])
  have hK₀_le : K₀ ≤ Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))) := by
    intro c hc
    obtain ⟨r, hr⟩ := orderOf_dvd_natCard (⟨c, hc⟩ : K₀)
    rw [hK₀_card] at hr
    have hcp : (⟨c, hc⟩ : K₀) ^ p = 1 :=
      (congrArg ((⟨c, hc⟩ : K₀) ^ ·) hr).trans (by rw [pow_mul, pow_orderOf_eq_one, one_pow])
    have hval0 : (p : ZMod (p ^ 2)) * Multiplicative.toAdd c = 0 := by
      simpa [toAdd_pow, nsmul_eq_mul] using congrArg Multiplicative.toAdd (congrArg Subtype.val hcp)
    have hdvd_sq : p ^ 2 ∣ p * (Multiplicative.toAdd c).val :=
      (ZMod.natCast_eq_zero_iff _ _).mp (by push_cast; simp [hval0])
    obtain ⟨q, hq⟩ := hdvd_sq
    have hdvd : p ∣ (Multiplicative.toAdd c).val :=
      ⟨q, Nat.mul_left_cancel hp.pos (by calc p * (Multiplicative.toAdd c).val = p ^ 2 * q := hq
        _ = p * (p * q) := by rw [sq, mul_assoc])⟩
    obtain ⟨q, hq⟩ := hdvd
    rw [Subgroup.mem_zpowers_iff]
    refine ⟨(q : ℤ), Multiplicative.toAdd.injective ?_⟩
    rw [← ofAdd_zsmul, toAdd_ofAdd, zsmul_eq_mul, Int.cast_natCast]
    calc (q : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = ((p * q : ℕ) : ZMod (p ^ 2)) := by
          push_cast; ring
      _ = ((Multiplicative.toAdd c).val : ZMod (p ^ 2)) := by rw [← hq]
      _ = Multiplicative.toAdd c := ZMod.natCast_zmod_val _
  rw [← hK₀_map, subgroup_eq_of_le_of_natCard_eq hK₀_le
    (hK₀_card.trans (natCard_zpowers_primeSq p).symm)]

/-- Endomorphism of $M_{p^3}$ sending $u \mapsto u^c$ and $v \mapsto v$. -/
@[expose] noncomputable def modularZeroEnd (p c : ℕ) [Fact p.Prime] :
    ModularMaximalCyclicGroup p 0 →* ModularMaximalCyclicGroup p 0 :=
  ModularMaximalCyclicGroup.liftHomZero p
    ((ModularMaximalCyclicGroup.genU p) ^ c) (ModularMaximalCyclicGroup.genV p)
    (by rw [← pow_mul, mul_comm c, pow_mul, ModularMaximalCyclicGroup.genU_pow_sq p, one_pow])
    (ModularMaximalCyclicGroup.genV_pow p)
    (by
      induction c with
      | zero => simp
      | succ n ih =>
          rw [pow_succ (ModularMaximalCyclicGroup.genU p) n, ← mul_assoc, ih, mul_assoc,
            ModularMaximalCyclicGroup.genV_mul_genU p, ← mul_assoc,
            ← (Commute.self_pow (ModularMaximalCyclicGroup.genU p) n).symm.mul_pow (p + 1)])

private lemma modular_genU_pow_of_zmod_eq_one {p m : ℕ} [Fact p.Prime]
    (hm : (m : ZMod (p ^ 2)) = 1) :
    (ModularMaximalCyclicGroup.genU p) ^ m = ModularMaximalCyclicGroup.genU p := by
  have hp : p.Prime := Fact.out
  have h1lt : 1 < p ^ 2 := one_lt_pow₀ hp.one_lt (by decide)
  have hne : p ^ 2 ≠ 1 := h1lt.ne'
  have hmod : m % p ^ 2 = 1 := by
    rw [← ZMod.val_natCast, hm, ZMod.val_one'' hne]
  rw [← Nat.div_add_mod m (p ^ 2), hmod, pow_add, pow_mul,
    ModularMaximalCyclicGroup.genU_pow_sq p, one_pow, one_mul, pow_one]

/-- Extend any automorphism of $Z(M_{p^3})$ to an automorphism of $M_{p^3}$. -/
@[expose] noncomputable def extendCenterAutModularZero (p : ℕ) [Fact p.Prime]
    (α_Z : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
      ↥(Subgroup.center (ModularMaximalCyclicGroup p 0))) :
    ModularMaximalCyclicGroup p 0 ≃* ModularMaximalCyclicGroup p 0 := by
  have hp : p.Prime := Fact.out
  let u_p : Subgroup.center (ModularMaximalCyclicGroup p 0) :=
    ⟨(ModularMaximalCyclicGroup.genU p) ^ p, modular_genU_pow_prime_mem_center p⟩
  have hzM_eq : Subgroup.zpowers u_p = ⊤ := by
    refine subgroup_eq_of_le_of_natCard_eq le_top ?_
    rw [Nat.card_zpowers, Subgroup.orderOf_mk,
      orderOf_eq_prime (modular_genU_pow_prime_pow_prime p)
        ModularMaximalCyclicGroup.genU_pow_prime_ne_one,
      natCard_eq_of_equiv Subgroup.topEquiv.toEquiv,
      (isExtraspecialPGroup_iff.mp (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)).2.2.2]
  have hex' := Subgroup.mem_zpowers_iff.mp (by rw [hzM_eq]; trivial : α_Z u_p ∈
      Subgroup.zpowers u_p)
  let k : ℤ := Classical.choose hex'
  have hk : u_p ^ k = α_Z u_p := Classical.choose_spec hex'
  let c : ℕ := (k : ZMod (p ^ 2)).val
  have hup_p : u_p ^ p = 1 :=
    Subtype.ext (by rw [Subgroup.coe_pow]; exact modular_genU_pow_prime_pow_prime p)
  have hup_c : u_p ^ c = α_Z u_p := by
    have hcast : ((c : ℤ) : ZMod (p ^ 2)) = (k : ZMod (p ^ 2)) := by simp [c]
    have hdvd : (p : ℤ) ∣ (c : ℤ) - k :=
      dvd_trans (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0))
        (by simpa [Nat.cast_pow] using
          (ZMod.intCast_eq_intCast_iff_dvd_sub k (c : ℤ) (p ^ 2)).mp hcast.symm)
    obtain ⟨q, hq⟩ := hdvd
    have hck : (c : ℤ) = k + (p : ℤ) * q := by linarith
    rw [← zpow_natCast, hck, zpow_add, zpow_mul, zpow_natCast, hup_p, one_zpow, mul_one, hk]
  have hndvd : ¬ (p ∣ c) := by
    rintro ⟨q, hq⟩
    have h1 : α_Z u_p = 1 := by rw [← hup_c, hq, pow_mul, hup_p, one_pow]
    exact ModularMaximalCyclicGroup.genU_pow_prime_ne_one
      (congrArg Subtype.val (α_Z.injective (h1.trans (map_one α_Z).symm)))
  have hunit : IsUnit ((c : ℕ) : ZMod (p ^ 2)) :=
    (ZMod.isUnit_iff_coprime c (p ^ 2)).mpr
      (((hp.coprime_iff_not_dvd).mpr hndvd).pow_left 2).symm
  let c' : ℕ := ((hunit.unit⁻¹ : (ZMod (p ^ 2))ˣ) : ZMod (p ^ 2)).val
  have hcc' : ((c * c' : ℕ) : ZMod (p ^ 2)) = 1 := by
    rw [Nat.cast_mul]; conv_lhs => arg 2; dsimp only [c']; rw [ZMod.natCast_zmod_val]
    exact Units.mul_inv hunit.unit
  have hc'c : ((c' * c : ℕ) : ZMod (p ^ 2)) = 1 := by
    rw [Nat.cast_mul]; conv_lhs => arg 1; dsimp only [c']; rw [ZMod.natCast_zmod_val]
    exact Units.inv_mul hunit.unit
  exact
    { toFun := modularZeroEnd p c
      invFun := modularZeroEnd p c'
      left_inv := fun g ↦ by
        rw [modular_decomp g, map_mul, map_pow, map_pow]
        dsimp only [modularZeroEnd]
        rw [ModularMaximalCyclicGroup.liftHomZero_genU,
          ModularMaximalCyclicGroup.liftHomZero_genV, ← pow_mul, map_mul, map_pow, map_pow,
          ModularMaximalCyclicGroup.liftHomZero_genU,
          ModularMaximalCyclicGroup.liftHomZero_genV, ← pow_mul, ← mul_assoc, pow_mul,
          modular_genU_pow_of_zmod_eq_one hc'c]
      right_inv := fun g ↦ by
        rw [modular_decomp g, map_mul, map_pow, map_pow]
        dsimp only [modularZeroEnd]
        rw [ModularMaximalCyclicGroup.liftHomZero_genU,
          ModularMaximalCyclicGroup.liftHomZero_genV, ← pow_mul, map_mul, map_pow, map_pow,
          ModularMaximalCyclicGroup.liftHomZero_genU,
          ModularMaximalCyclicGroup.liftHomZero_genV, ← pow_mul, ← mul_assoc, pow_mul,
          modular_genU_pow_of_zmod_eq_one hcc']
      map_mul' := map_mul (modularZeroEnd p c) }

/-- Specification of `extendCenterAutModularZero` on $Z(M_{p^3})$. -/
lemma extendCenterAutModularZero_spec (p : ℕ) [Fact p.Prime]
    (α_Z : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
      ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)))
    (z : Subgroup.center (ModularMaximalCyclicGroup p 0)) :
    extendCenterAutModularZero p α_Z (z : ModularMaximalCyclicGroup p 0) =
      (α_Z z : ModularMaximalCyclicGroup p 0) := by
  let u_p : Subgroup.center (ModularMaximalCyclicGroup p 0) :=
    ⟨(ModularMaximalCyclicGroup.genU p) ^ p, modular_genU_pow_prime_mem_center p⟩
  have hzM_eq : Subgroup.zpowers u_p = ⊤ := by
    refine subgroup_eq_of_le_of_natCard_eq le_top ?_
    rw [Nat.card_zpowers, Subgroup.orderOf_mk,
      orderOf_eq_prime (modular_genU_pow_prime_pow_prime p)
        ModularMaximalCyclicGroup.genU_pow_prime_ne_one,
      natCard_eq_of_equiv Subgroup.topEquiv.toEquiv,
      (isExtraspecialPGroup_iff.mp (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)).2.2.2]
  have hex' := Subgroup.mem_zpowers_iff.mp (by rw [hzM_eq]; trivial : α_Z u_p ∈
      Subgroup.zpowers u_p)
  let k : ℤ := Classical.choose hex'
  have hk : u_p ^ k = α_Z u_p := Classical.choose_spec hex'
  let c : ℕ := (k : ZMod (p ^ 2)).val
  have hup_p : u_p ^ p = 1 :=
    Subtype.ext (by rw [Subgroup.coe_pow]; exact modular_genU_pow_prime_pow_prime p)
  have hup_c : u_p ^ c = α_Z u_p := by
    have hcast : ((c : ℤ) : ZMod (p ^ 2)) = (k : ZMod (p ^ 2)) := by simp [c]
    have hdvd : (p : ℤ) ∣ (c : ℤ) - k :=
      dvd_trans (dvd_pow_self (p : ℤ) (by decide : 2 ≠ 0))
        (by simpa [Nat.cast_pow] using
          (ZMod.intCast_eq_intCast_iff_dvd_sub k (c : ℤ) (p ^ 2)).mp hcast.symm)
    obtain ⟨q, hq⟩ := hdvd
    have hck : (c : ℤ) = k + (p : ℤ) * q := by linarith
    rw [← zpow_natCast, hck, zpow_add, zpow_mul, zpow_natCast, hup_p, one_zpow, mul_one, hk]
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (by rw [hzM_eq]; trivial : z ∈ Subgroup.zpowers u_p)
  rw [← hj, Subgroup.coe_zpow, map_zpow, map_zpow, Subgroup.coe_zpow]; congr 1
  change (modularZeroEnd p c) ((ModularMaximalCyclicGroup.genU p) ^ p) =
    (α_Z u_p : ModularMaximalCyclicGroup p 0)
  dsimp only [modularZeroEnd]
  rw [map_pow, ModularMaximalCyclicGroup.liftHomZero_genU, ← pow_mul, mul_comm, pow_mul]
  exact congrArg Subtype.val hup_c

private noncomputable def hePowCp2SuccStep1 {p k : ℕ} [Fact p.Prime]
    (ihk : HePowCp2 p (k + 1) ≃*
      Group.CentralProduct (le_refl (Subgroup.center (ModPow p (k + 1))))
        (by rw [Subgroup.center_eq_top]; exact le_top)
        (centerIsoCyclicPrimeSq (isExtraspecialPGroup_modPow (Nat.succ_pos k)))) :
    Σ (θ_Z_to_H : ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))) ≃*
        ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))),
      HePowCp2 p (k + 2) ≃*
        Group.CentralProduct (le_refl (Subgroup.center (ModPow p (k + 1))))
          (show (Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))).map
              (Group.CentralProduct.inl
                (show Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))) ≤
                    Subgroup.center (Multiplicative (ZMod (p ^ 2))) by
                  rw [Subgroup.center_eq_top]; exact le_top)
                (le_refl _) θ_Z_to_H) ≤
              Subgroup.center (Group.CentralProduct
                (show Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))) ≤
                    Subgroup.center (Multiplicative (ZMod (p ^ 2))) by
                  rw [Subgroup.center_eq_top]; exact le_top)
                (le_refl _) θ_Z_to_H) by
            rintro _ ⟨z, _, rfl⟩; exact inl_mem_center_of_mem_center _ _ _ (by
              rw [Subgroup.center_eq_top]; trivial))
          ((centerIsoCyclicPrimeSq (isExtraspecialPGroup_modPow (Nat.succ_pos k))).trans
            ((Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))).equivMapOfInjective
              (Group.CentralProduct.inl _ (le_refl _) θ_Z_to_H)
              (Group.CentralProduct.inl_injective _ _ _))) := by
  have hZ_p2 : Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))) ≤
      Subgroup.center (Multiplicative (ZMod (p ^ 2))) :=
          by rw [Subgroup.center_eq_top]; exact le_top
  have hH_card :=
    (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_heisenbergGroup_zmod (p := p))).2.2.2
  have hHk1 := isExtraspecialPGroup_hePow (p := p) (Nat.succ_pos k)
  have hMk1 := isExtraspecialPGroup_modPow (p := p) (Nat.succ_pos k)
  let θ_H_step := centerIsoOfPrimeOrder hH_card (isExtraspecialPGroup_iff.mp hHk1).2.2.2
  let Z_Hk1_Cp2 := (Subgroup.center (HePow p (k + 1))).map
    (Group.CentralProduct.inl (le_refl (Subgroup.center (HePow p (k + 1)))) hZ_p2
      (centerIsoCyclicPrimeSq hHk1))
  have hZ_Hk1_Cp2 : Z_Hk1_Cp2 ≤ Subgroup.center (HePowCp2 p (k + 1)) := by
    rintro _ ⟨z, hz, rfl⟩; exact inl_mem_center_of_mem_center _ hZ_p2 _ hz
  let Z_Mk1_Cp2 := Z_Hk1_Cp2.map ihk.toMonoidHom
  have hZ_Mk1_Cp2 : Z_Mk1_Cp2 ≤ Subgroup.center
      (Group.CentralProduct (le_refl (Subgroup.center (ModPow p (k + 1)))) hZ_p2
        (centerIsoCyclicPrimeSq hMk1)) := by
    rintro _ ⟨w, hw, rfl⟩
    exact Subgroup.mem_center_iff.mpr fun q ↦ by
      obtain ⟨q', rfl⟩ := ihk.surjective q
      simp only [MulEquiv.coe_toMonoidHom, ← map_mul]
      exact congrArg ihk (Subgroup.mem_center_iff.mp (hZ_Hk1_Cp2 hw) q')
  have hcard_Z_Mk1 : Nat.card Z_Mk1_Cp2 = p :=
    (natCard_eq_of_equiv (Z_Hk1_Cp2.equivMapOfInjective ihk.toMonoidHom
        ihk.injective).toEquiv).symm.trans
      ((natCard_eq_of_equiv ((Subgroup.center (HePow p (k + 1))).equivMapOfInjective _
        (Group.CentralProduct.inl_injective _ hZ_p2 (centerIsoCyclicPrimeSq
            hHk1))).toEquiv).symm.trans
        (isExtraspecialPGroup_iff.mp hHk1).2.2.2)
  have hZ_Mk1_eq := eq_map_inr_zpowers_of_natCard_eq_prime
    (centerIsoCyclicPrimeSq hMk1) Z_Mk1_Cp2 hZ_Mk1_Cp2 hcard_Z_Mk1
  let θ_H_to_ZH : ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) ≃* ↥Z_Hk1_Cp2 :=
    θ_H_step.trans ((Subgroup.center (HePow p (k + 1))).equivMapOfInjective _
      (Group.CentralProduct.inl_injective _ hZ_p2 (centerIsoCyclicPrimeSq hHk1)))
  let θ_H_to_ZM : ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) ≃* ↥Z_Mk1_Cp2 :=
    θ_H_to_ZH.trans (Z_Hk1_Cp2.equivMapOfInjective ihk.toMonoidHom ihk.injective)
  let θ_Z_to_H := (((Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))).equivMapOfInjective
    (Group.CentralProduct.inr (le_refl (Subgroup.center (ModPow p (k + 1)))) hZ_p2
      (centerIsoCyclicPrimeSq hMk1))
    (Group.CentralProduct.inr_injective _ hZ_p2 (centerIsoCyclicPrimeSq hMk1))).trans
    (MulEquiv.subgroupCongr hZ_Mk1_eq.symm)).trans θ_H_to_ZM.symm
  refine ⟨θ_Z_to_H, ?_⟩
  have hHk2 := isExtraspecialPGroup_hePow (p := p) (Nat.succ_pos (k + 1))
  let Hk2_cp := Group.CentralProduct
    (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
    (le_refl (Subgroup.center (HePow p (k + 1)))) θ_H_step
  have hZ_H_in_Hk2 : (Subgroup.center (HePow p (k + 1))).map
      (Group.CentralProduct.inr
        (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
        (le_refl (Subgroup.center (HePow p (k + 1)))) θ_H_step) ≤
      Subgroup.center Hk2_cp := by
    rintro _ ⟨z, hz, rfl⟩; exact inr_mem_center_of_mem_center _ _ θ_H_step hz
  have hZ_Hk2_eq : (Subgroup.center (HePow p (k + 1))).map
      (Group.CentralProduct.inr
        (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
        (le_refl (Subgroup.center (HePow p (k + 1)))) θ_H_step) =
      Subgroup.center Hk2_cp := by
    refine subgroup_eq_of_le_of_natCard_eq hZ_H_in_Hk2 ?_
    exact (natCard_eq_of_equiv ((Subgroup.center (HePow p (k + 1))).equivMapOfInjective _
        (Group.CentralProduct.inr_injective _ _ θ_H_step)).symm.toEquiv).trans
        ((isExtraspecialPGroup_iff.mp hHk1).2.2.2.trans
          (isExtraspecialPGroup_iff.mp hHk2).2.2.2.symm)
  let θ_want : ↥(Subgroup.center Hk2_cp) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))) :=
    ((MulEquiv.subgroupCongr hZ_Hk2_eq.symm).trans
      ((Subgroup.center (HePow p (k + 1))).equivMapOfInjective
        (Group.CentralProduct.inr
          (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
          (le_refl (Subgroup.center (HePow p (k + 1)))) θ_H_step)
        (Group.CentralProduct.inr_injective _ _ θ_H_step)).symm).trans
      (centerIsoCyclicPrimeSq hHk1)
  let e0_theta : HePowCp2 p (k + 2) ≃*
      Group.CentralProduct (le_refl (Subgroup.center Hk2_cp)) hZ_p2 θ_want :=
    centralProductPrimeSq_independent_of_theta
      (le_refl (Subgroup.center Hk2_cp)) (centerIsoCyclicPrimeSq hHk2) θ_want
  let e0_sub := centralProductMulEquivOfMulEquiv
    (le_refl (Subgroup.center Hk2_cp)) hZ_p2 hZ_H_in_Hk2 hZ_p2 θ_want
    (MulEquiv.refl Hk2_cp) (MulEquiv.refl (Multiplicative (ZMod (p ^ 2))))
    (MulEquiv.subgroupCongr hZ_Hk2_eq.symm)
    (MulEquiv.refl ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  let e1 := centralProductAssocMulEquiv
    (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
    (le_refl (Subgroup.center (HePow p (k + 1)))) hZ_p2 θ_H_step (centerIsoCyclicPrimeSq hHk1)
  let e2 := centralProductMulEquivOfMulEquiv
    (le_refl _) hZ_Hk1_Cp2 (le_refl _) hZ_Mk1_Cp2
    θ_H_to_ZH (MulEquiv.refl _) ihk (MulEquiv.refl _)
    (Z_Hk1_Cp2.equivMapOfInjective ihk.toMonoidHom ihk.injective) (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hZ_Mk1_inr : (Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))).map
      (Group.CentralProduct.inr (le_refl (Subgroup.center (ModPow p (k + 1)))) hZ_p2
        (centerIsoCyclicPrimeSq hMk1)) ≤
      Subgroup.center (Group.CentralProduct (le_refl (Subgroup.center (ModPow p (k + 1)))) hZ_p2
        (centerIsoCyclicPrimeSq hMk1)) := by
    rw [← hZ_Mk1_eq]; exact hZ_Mk1_Cp2
  let e3 := (centralProductMulEquivOfMulEquiv
      (le_refl _) hZ_Mk1_Cp2 (le_refl _) hZ_Mk1_inr θ_H_to_ZM
      (MulEquiv.refl _) (MulEquiv.refl _) (MulEquiv.refl _) (MulEquiv.subgroupCongr hZ_Mk1_eq)
      (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
    (centralProductSymmMulEquiv (le_refl _) hZ_Mk1_inr
      (θ_H_to_ZM.trans (MulEquiv.subgroupCongr hZ_Mk1_eq)))
  let θ_mid_to_Z :
      ↥((Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))).map
        (Group.CentralProduct.inr (le_refl (Subgroup.center (ModPow p (k + 1)))) hZ_p2
          (centerIsoCyclicPrimeSq hMk1))) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))) :=
    ((Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))).equivMapOfInjective
      (Group.CentralProduct.inr (le_refl (Subgroup.center (ModPow p (k + 1)))) hZ_p2
        (centerIsoCyclicPrimeSq hMk1))
      (Group.CentralProduct.inr_injective _ hZ_p2 _)).symm
  let θ_M_to_mid : ↥(Subgroup.center (ModPow p (k + 1))) ≃*
      ↥((Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))).map
        (Group.CentralProduct.inr (le_refl (Subgroup.center (ModPow p (k + 1)))) hZ_p2
          (centerIsoCyclicPrimeSq hMk1))) :=
    (centerIsoCyclicPrimeSq hMk1).trans θ_mid_to_Z.symm
  have hθ_eq : (θ_H_to_ZM.trans (MulEquiv.subgroupCongr hZ_Mk1_eq)).symm =
      θ_mid_to_Z.trans θ_Z_to_H := by
    refine MulEquiv.ext fun z ↦ Subtype.ext ?_
    dsimp only [θ_Z_to_H, θ_mid_to_Z, MulEquiv.trans_apply, MulEquiv.symm_trans_apply]
    simp only [MulEquiv.apply_symm_apply]
    rfl
  let e34 := centralProductMulEquivOfThetaEq hZ_Mk1_inr (le_refl _) hθ_eq
  let e4 := centralProductAssocMulEquiv (le_refl (Subgroup.center (ModPow p (k + 1))))
    hZ_p2 (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
    (centerIsoCyclicPrimeSq hMk1) θ_Z_to_H
  exact (((((e0_theta.trans e0_sub).trans e1).trans e2).trans e3).trans e34).trans e4

private noncomputable def hePowCp2SuccStep2 {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (θ_Z_to_H : ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))) ≃*
      ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) :
    Group.CentralProduct (le_refl (Subgroup.center (ModPow p (k + 1))))
        (show (Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))).map
            (Group.CentralProduct.inl
              (show Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))) ≤
                  Subgroup.center (Multiplicative (ZMod (p ^ 2))) by
                rw [Subgroup.center_eq_top]; exact le_top)
              (le_refl _) θ_Z_to_H) ≤
            Subgroup.center (Group.CentralProduct
              (show Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))) ≤
                  Subgroup.center (Multiplicative (ZMod (p ^ 2))) by
                rw [Subgroup.center_eq_top]; exact le_top)
              (le_refl _) θ_Z_to_H) by
          rintro _ ⟨z, _, rfl⟩; exact inl_mem_center_of_mem_center _ _ _ (by
            rw [Subgroup.center_eq_top]; trivial))
        ((centerIsoCyclicPrimeSq (isExtraspecialPGroup_modPow (Nat.succ_pos k))).trans
          ((Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))).equivMapOfInjective
            (Group.CentralProduct.inl _ (le_refl _) θ_Z_to_H)
            (Group.CentralProduct.inl_injective _ _ _))) ≃*
      Group.CentralProduct (le_refl (Subgroup.center (ModPow p (k + 2))))
        (by rw [Subgroup.center_eq_top]; exact le_top)
        (centerIsoCyclicPrimeSq (isExtraspecialPGroup_modPow (Nat.succ_pos (k + 1)))) := by
  have hZ_p2 : Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))) ≤
      Subgroup.center (Multiplicative (ZMod (p ^ 2))) :=
          by rw [Subgroup.center_eq_top]; exact le_top
  have hH_card :=
    (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_heisenbergGroup_zmod (p := p))).2.2.2
  have hM_card :=
    (isExtraspecialPGroup_iff.mp (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)).2.2.2
  have hMk1 := isExtraspecialPGroup_modPow (p := p) (Nat.succ_pos k)
  let Z_Cp2_H := (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))).map
    (Group.CentralProduct.inr hZ_p2
      (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) θ_Z_to_H)
  have hZ_Cp2_H : Z_Cp2_H ≤ Subgroup.center _ := by
    rintro _ ⟨z, hz, rfl⟩; exact inr_mem_center_of_mem_center hZ_p2 _ _ hz
  let swapH := centralProductSymmMulEquiv hZ_p2
    (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) θ_Z_to_H
  let stepHM : Group.CentralProduct hZ_p2
      (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) θ_Z_to_H ≃*
      Group.CentralProduct (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) hZ_p2
        (centerIsoCyclicPrimeSq (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)) :=
    swapH.trans (heCentralCp2MulEquivModCentralCp2 hp2)
  let Z_in_MCp2 := Z_Cp2_H.map stepHM.toMonoidHom
  have hZ_in_MCp2 : Z_in_MCp2 ≤ Subgroup.center
      (Group.CentralProduct (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) hZ_p2
        (centerIsoCyclicPrimeSq (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p))) := by
    rintro _ ⟨w, hw, rfl⟩
    exact Subgroup.mem_center_iff.mpr fun q ↦ by
      obtain ⟨q', rfl⟩ := stepHM.surjective q
      simp only [MulEquiv.coe_toMonoidHom, ← map_mul]
      exact congrArg stepHM (Subgroup.mem_center_iff.mp (hZ_Cp2_H hw) q')
  have hcard_Z_MCp2 : Nat.card Z_in_MCp2 = p :=
    (natCard_eq_of_equiv (Z_Cp2_H.equivMapOfInjective stepHM.toMonoidHom
        stepHM.injective).toEquiv).symm.trans
      ((natCard_eq_of_equiv ((Subgroup.center (TauCeti.HeisenbergGroup (ZMod
          p))).equivMapOfInjective _
        (Group.CentralProduct.inr_injective hZ_p2 _ _)).toEquiv).symm.trans hH_card)
  have hZ_MCp2_eq := eq_map_inr_zpowers_of_natCard_eq_prime
    (centerIsoCyclicPrimeSq (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p))
    Z_in_MCp2 hZ_in_MCp2 hcard_Z_MCp2
  have hZ_M_inl_eq_inr : (Subgroup.center (ModularMaximalCyclicGroup p 0)).map
      (Group.CentralProduct.inl (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) hZ_p2
        (centerIsoCyclicPrimeSq (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p))) =
      (Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))).map
        (Group.CentralProduct.inr (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) hZ_p2
          (centerIsoCyclicPrimeSq (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p))) := by
    ext x; refine ⟨?_, ?_⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨_, ((centerIsoCyclicPrimeSq
        (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)) ⟨z, hz⟩).2,
        (Group.CentralProduct.inl_coe_eq_inr_theta _ hZ_p2 _ ⟨z, hz⟩).symm⟩
    · rintro ⟨c, hc, rfl⟩
      obtain ⟨z, hz⟩ := (centerIsoCyclicPrimeSq
        (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)).surjective ⟨c, hc⟩
      exact ⟨z.1, z.2, (Group.CentralProduct.inl_coe_eq_inr_theta _ hZ_p2 _ z).trans
        (congrArg (Group.CentralProduct.inr _ hZ_p2 _) (congrArg Subtype.val hz))⟩
  have hZ_Cp2_H_eq : (Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))).map
      (Group.CentralProduct.inl hZ_p2
        (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) θ_Z_to_H) = Z_Cp2_H := by
    ext x; refine ⟨?_, ?_⟩
    · rintro ⟨c, hc, rfl⟩
      exact ⟨_, (θ_Z_to_H ⟨c, hc⟩).2,
        (Group.CentralProduct.inl_coe_eq_inr_theta hZ_p2 _ θ_Z_to_H ⟨c, hc⟩).symm⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨c, hc⟩ := θ_Z_to_H.surjective ⟨z, hz⟩
      exact ⟨c.1, c.2, (Group.CentralProduct.inl_coe_eq_inr_theta hZ_p2 _ θ_Z_to_H c).trans
        (congrArg (Group.CentralProduct.inr hZ_p2 _ θ_Z_to_H) (congrArg Subtype.val hc))⟩
  have hZ_M_inl : (Subgroup.center (ModularMaximalCyclicGroup p 0)).map
      (Group.CentralProduct.inl (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) hZ_p2
        (centerIsoCyclicPrimeSq (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p))) ≤
      Subgroup.center (Group.CentralProduct
        (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) hZ_p2
        (centerIsoCyclicPrimeSq (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p))) := by
    rw [hZ_M_inl_eq_inr, ← hZ_MCp2_eq]; exact hZ_in_MCp2
  let θ_e5 := ((((centerIsoCyclicPrimeSq hMk1).trans
    ((Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))).equivMapOfInjective
      (Group.CentralProduct.inl hZ_p2 _ θ_Z_to_H)
      (Group.CentralProduct.inl_injective hZ_p2 _ _))).trans
    (MulEquiv.subgroupCongr hZ_Cp2_H_eq)).trans
    ((Z_Cp2_H.equivMapOfInjective stepHM.toMonoidHom stepHM.injective).trans
      (MulEquiv.subgroupCongr (hZ_MCp2_eq.trans hZ_M_inl_eq_inr.symm)))).trans
    ((Subgroup.center (ModularMaximalCyclicGroup p 0)).equivMapOfInjective
      (Group.CentralProduct.inl _ hZ_p2 _) (Group.CentralProduct.inl_injective _ hZ_p2 _)).symm
  let e5 := centralProductMulEquivOfMulEquiv
    (le_refl _) (by rw [hZ_Cp2_H_eq]; exact hZ_Cp2_H)
    (le_refl _) hZ_M_inl
    ((centerIsoCyclicPrimeSq hMk1).trans
      ((Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))).equivMapOfInjective
        (Group.CentralProduct.inl hZ_p2 _ θ_Z_to_H)
        (Group.CentralProduct.inl_injective hZ_p2 _ _)))
    (MulEquiv.refl _) stepHM (MulEquiv.refl _)
    ((MulEquiv.subgroupCongr hZ_Cp2_H_eq).trans
      ((Z_Cp2_H.equivMapOfInjective stepHM.toMonoidHom stepHM.injective).trans
        (MulEquiv.subgroupCongr (hZ_MCp2_eq.trans hZ_M_inl_eq_inr.symm))))
    (fun _ ↦ rfl) (fun _ ↦ rfl)
  have hθ_e5 :
      ((((centerIsoCyclicPrimeSq hMk1).trans
        ((Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))).equivMapOfInjective
          (Group.CentralProduct.inl hZ_p2 _ θ_Z_to_H)
          (Group.CentralProduct.inl_injective hZ_p2 _ _))).trans
        (MulEquiv.subgroupCongr hZ_Cp2_H_eq)).trans
        ((Z_Cp2_H.equivMapOfInjective stepHM.toMonoidHom stepHM.injective).trans
          (MulEquiv.subgroupCongr (hZ_MCp2_eq.trans hZ_M_inl_eq_inr.symm)))) =
      θ_e5.trans
        ((Subgroup.center (ModularMaximalCyclicGroup p 0)).equivMapOfInjective
          (Group.CentralProduct.inl _ hZ_p2 _) (Group.CentralProduct.inl_injective _ hZ_p2 _)) := by
    ext z; simp [θ_e5]
  let e56 := centralProductMulEquivOfThetaEq (le_refl _) hZ_M_inl hθ_e5
  let e6 := (centralProductAssocMulEquiv (le_refl (Subgroup.center (ModPow p (k + 1))))
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) hZ_p2 θ_e5
    (centerIsoCyclicPrimeSq (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p))).symm
  let swapM := centralProductSymmMulEquiv
    (le_refl (Subgroup.center (ModPow p (k + 1))))
    (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) θ_e5
  let θ_M_step : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
      ↥(Subgroup.center (ModPow p (k + 1))) :=
    centerIsoOfPrimeOrder hM_card (isExtraspecialPGroup_iff.mp hMk1).2.2.2
  let α_Z : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
      ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) := θ_e5.symm.trans θ_M_step.symm
  let e_swapM_to_Mk2 : Group.CentralProduct
      (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
      (le_refl (Subgroup.center (ModPow p (k + 1)))) θ_e5.symm ≃* ModPow p (k + 2) :=
    (centralProductMulEquivOfAut (le_refl _) (le_refl _) θ_e5.symm
      (extendCenterAutModularZero p α_Z) α_Z (extendCenterAutModularZero_spec p α_Z)).trans
      (centralProductMulEquivOfThetaEq (le_refl _) (le_refl _) (MulEquiv.ext fun z ↦ by
        simp only [α_Z, MulEquiv.symm_trans_apply, MulEquiv.symm_symm, MulEquiv.trans_apply,
          MulEquiv.symm_apply_apply]; rfl))
  let eL : Group.CentralProduct
      (le_refl (Subgroup.center (ModPow p (k + 1))))
      (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) θ_e5 ≃* ModPow p (k + 2) :=
    swapM.trans e_swapM_to_Mk2
  let Z_M_inr := (Subgroup.center (ModularMaximalCyclicGroup p 0)).map
    (Group.CentralProduct.inr (le_refl (Subgroup.center (ModPow p (k + 1))))
      (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) θ_e5)
  have hZ_M_inr : Z_M_inr ≤ Subgroup.center _ := by
    rintro _ ⟨z, hz, rfl⟩; exact inr_mem_center_of_mem_center _ _ _ hz
  have hZ_L_map : Z_M_inr.map eL.toMonoidHom = Subgroup.center (ModPow p (k + 2)) := by
    refine subgroup_eq_of_le_of_natCard_eq ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact Subgroup.mem_center_iff.mpr fun q ↦ by
        obtain ⟨q', rfl⟩ := eL.surjective q
        simp only [MulEquiv.coe_toMonoidHom, ← map_mul]
        exact congrArg eL (Subgroup.mem_center_iff.mp (hZ_M_inr hw) q')
    · exact (natCard_eq_of_equiv
        (Z_M_inr.equivMapOfInjective eL.toMonoidHom eL.injective).toEquiv).symm.trans <|
        (natCard_eq_of_equiv ((Subgroup.center (ModularMaximalCyclicGroup p 0)).equivMapOfInjective
          _ (Group.CentralProduct.inr_injective _ _ _)).toEquiv).symm.trans <|
          hM_card.trans (isExtraspecialPGroup_iff.mp
            (isExtraspecialPGroup_modPow (Nat.succ_pos (k + 1)))).2.2.2.symm
  let eL_Z : ↥Z_M_inr ≃* ↥(Subgroup.center (ModPow p (k + 2))) :=
    (Z_M_inr.equivMapOfInjective eL.toMonoidHom eL.injective).trans
      (MulEquiv.subgroupCongr hZ_L_map)
  let e_lift := centralProductMulEquivOfMulEquiv
    hZ_M_inr hZ_p2 (le_refl (Subgroup.center (ModPow p (k + 2)))) hZ_p2
    (((Subgroup.center (ModularMaximalCyclicGroup p 0)).equivMapOfInjective
      (Group.CentralProduct.inr _ _ θ_e5)
      (Group.CentralProduct.inr_injective _ _ _)).symm.trans
      (centerIsoCyclicPrimeSq (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)))
    eL (MulEquiv.refl _) eL_Z (MulEquiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl)
  exact (((e5.trans e56).trans e6).trans e_lift).trans
    (centralProductPrimeSq_independent_of_theta (le_refl _) _
      (centerIsoCyclicPrimeSq (isExtraspecialPGroup_modPow (Nat.succ_pos (k + 1)))))
/-- Isomorphism $He_p^{\circ n} \circ C_{p^2} \simeq_* M_{p^3}^{\circ n} \circ C_{p^2}$ for odd
prime $p$ and $n \ge 1$ (`main.tex` line 127). -/
noncomputable def hePowCp2MulEquivModPowCentralCp2 {p n : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    HePowCp2 p n ≃*
      Group.CentralProduct (le_refl (Subgroup.center (ModPow p n)))
        (by rw [Subgroup.center_eq_top]; exact le_top)
        (centerIsoCyclicPrimeSq (isExtraspecialPGroup_modPow hn)) := by
  rcases n with _ | m
  · omega
  induction m with
  | zero => exact heCentralCp2MulEquivModCentralCp2 hp2
  | succ k ih =>
    obtain ⟨θ_Z_to_H, s1⟩ := hePowCp2SuccStep1 (ih (Nat.succ_pos k))
    exact s1.trans (hePowCp2SuccStep2 hp2 θ_Z_to_H)


end Papers.arxiv_2405_04141

end
