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

public import Papers.arxiv_2405_04141.ModularFactorExchange
public import Papers.arxiv_2405_04141.OddIteratedFactorExchange
public import Papers.arxiv_2405_04141.TwoGroupFactorExchange

import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.GroupTheory.PGroup

/-!
# Classification of Finite Extraspecial $p$-Groups (`Lemma 2.1(i)`)

This module formalizes `Lemma 2.1(i)` of Mihai-Silviu Lazorec, *Element orders in extraspecial
groups* (`arXiv:2405.04141`, `main.tex`, lines 110–114): every
finite extraspecial $p$-group $G$ has order $p^{2n+1}$ for some $n \ge 1$, and
* if $p = 2$, $G \simeq_* D_8^{\circ n}$ or $G \simeq_* D_8^{\circ (n-1)} \circ Q_8$;
* if $p \ge 3$, $G \simeq_* He_p^{\circ n}$ or $G \simeq_* M_{p^3}^{\circ n}$.
-/

public section

namespace Papers.arxiv_2405_04141

open Subgroup
open scoped commutatorElement

/-! ### 1. Classification of Extraspecial Groups of Order $8$ -/

section BaseCaseTwo

private lemma isMulCommutative_of_forall_pow_two_eq_one {G : Type*} [Group G]
    (h : ∀ x : G, x ^ 2 = 1) : IsMulCommutative G := by
  have hinv : ∀ x : G, x⁻¹ = x := fun x ↦
    inv_eq_of_mul_eq_one_right (by simpa [sq] using h x)
  exact ⟨⟨fun a b ↦ by
    calc a * b = (a * b)⁻¹ := (hinv (a * b)).symm
      _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
      _ = b * a := by rw [hinv b, hinv a]⟩⟩

private lemma bijective_of_range_eq_top_of_natCard_eq {A B : Type*} [Group A] [Group B]
    [Finite A] [Finite B] (φ : A →* B)
    (hcard : Nat.card A = Nat.card B) (hrange : φ.range = ⊤) :
    Function.Bijective φ := by
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  exact (Fintype.bijective_iff_surjective_and_card φ).mpr
    ⟨MonoidHom.range_eq_top.mp hrange,
      Nat.card_eq_fintype_card.symm.trans (hcard.trans Nat.card_eq_fintype_card)⟩

/-- Every extraspecial $2$-group of order $8$ is isomorphic to $D_8$ or $Q_8$. -/
theorem nonempty_mulEquiv_dihedralFour_or_quaternionTwo {G : Type*} [Group G] [Finite G]
    (hG : IsExtraspecialPGroup 2 G) (hcard : Nat.card G = 8) :
    Nonempty (G ≃* DihedralGroup 4) ∨ Nonempty (G ≃* QuaternionGroup 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨hP, hΦ, hZ, hZcard⟩ := isExtraspecialPGroup_iff.mp hG
  have hnc : ¬ IsMulCommutative G := hG.not_isMulCommutative
  have hx4 : ∀ x : G, x ^ 4 = 1 := fun x ↦ by
    have hx_ag : x ^ 2 ^ 1 ∈ (⊤ : Subgroup G).agemo 2 1 :=
      Subgroup.pow_mem_agemo (p := 2) (k := 1) (Subgroup.mem_top x)
    rw [pow_one] at hx_ag
    have hx2Z : x ^ 2 ∈ Subgroup.center G :=
      hZ.le (hΦ.le (hP.top_agemo_one_le_frattini hx_ag))
    have hpow : (⟨x ^ 2, hx2Z⟩ : Subgroup.center G) ^ 2 = 1 := by
      let _ := Fintype.ofFinite ↥(Subgroup.center G)
      have hp0 : (⟨x ^ 2, hx2Z⟩ : Subgroup.center G) ^ Nat.card ↥(Subgroup.center G) = 1 := by
        rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
      rwa [hZcard] at hp0
    calc x ^ 4 = (x ^ 2) ^ 2 := by rw [← pow_mul]
      _ = 1 := congrArg Subtype.val hpow
  have hex : ∃ r : G, r ^ 2 ≠ 1 := by
    by_contra hall; push Not at hall
    exact hnc (isMulCommutative_of_forall_pow_two_eq_one hall)
  obtain ⟨r, hr2⟩ := hex
  have hord_r : orderOf r = 4 := by
    have hdvd : orderOf r ∣ 2 ^ 2 := by
      simpa using orderOf_dvd_of_pow_eq_one (hx4 r)
    rw [Nat.dvd_prime_pow Nat.prime_two] at hdvd
    obtain ⟨k, hk_le, hk_eq⟩ := hdvd
    interval_cases k
    · exfalso; apply hr2
      have hr1 : r = 1 := orderOf_eq_one_iff.mp (by simpa using hk_eq)
      rw [hr1, one_pow]
    · exfalso; apply hr2
      rw [← pow_orderOf_eq_one r, hk_eq, pow_one]
    · simpa using hk_eq
  let R : Subgroup G := Subgroup.zpowers r
  have hR_card : Nat.card R = 4 := (Nat.card_zpowers r).trans hord_r
  have hR_idx : R.index = 2 := by
    have hmul := R.card_mul_index
    rw [hR_card, hcard] at hmul
    omega
  have : R.Normal := Subgroup.normal_of_index_eq_two hR_idx
  have hR_ne_top : R ≠ ⊤ := fun htop ↦ by
    have h8 : Nat.card R = 8 := by rw [htop, natCard_eq_of_equiv Subgroup.topEquiv.toEquiv, hcard]
    omega
  obtain ⟨s, hsR⟩ : ∃ s : G, s ∉ R := by
    by_contra hall; push Not at hall
    exact hR_ne_top (eq_top_iff.mpr fun x _ ↦ hall x)
  have hs2_mem : s ^ 2 ∈ R := by
    let _ := Fintype.ofFinite (G ⧸ R)
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, ← hR_idx,
      Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    exact pow_card_eq_one
  have hconj_mem : s * r * s⁻¹ ∈ R := ‹R.Normal›.conj_mem r (Subgroup.mem_zpowers r) s
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hconj_mem
  let m : ℕ := (k % 4).toNat
  have hm_eq : (m : ℤ) = k % 4 := Int.toNat_of_nonneg (Int.emod_nonneg k (by decide))
  have hm_lt : m < 4 := Int.ofNat_lt.mp (hm_eq.symm ▸ Int.emod_lt_of_pos k (by decide))
  have hconj_m : r ^ m = s * r * s⁻¹ := by
    have hk_eq : k = (m : ℤ) + 4 * (k / 4) := by
      linarith [Int.emod_add_mul_ediv k 4]
    have hr4 : (r ^ (4 : ℤ)) ^ (k / 4) = 1 := by
      rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, hx4 r, one_zpow]
    calc r ^ m = r ^ (m : ℤ) := (zpow_natCast r m).symm
      _ = r ^ k := by rw [hk_eq, zpow_add, zpow_mul, zpow_natCast, hr4, mul_one]
      _ = s * r * s⁻¹ := hk
  have hsr : s * r = r⁻¹ * s := by
    interval_cases m
    · exfalso; apply hr2
      have hr1 : r = 1 := by
        calc r = s⁻¹ * (s * r * s⁻¹) * s := by group
          _ = s⁻¹ * 1 * s := by rw [← hconj_m, pow_zero]
          _ = 1 := by group
      rw [hr1, one_pow]
    · exfalso; apply hnc
      have hcomm_sr : s * r = r * s := by
        calc s * r = (s * r * s⁻¹) * s := by group
          _ = r * s := by rw [← hconj_m, pow_one]
      have hsup : R ⊔ Subgroup.zpowers s = ⊤ := by
        refine subgroup_eq_of_le_of_natCard_eq le_top ?_
        have hlt : Nat.card R < Nat.card ↥(R ⊔ Subgroup.zpowers s) :=
          Subgroup.card_lt_of_lt (lt_of_le_of_ne le_sup_left fun heq ↦
            hsR (heq ▸ (le_sup_right : Subgroup.zpowers s ≤ R ⊔ Subgroup.zpowers s)
              (Subgroup.mem_zpowers s)))
        have hdvd : Nat.card ↥(R ⊔ Subgroup.zpowers s) ∣ Nat.card G :=
          Subgroup.card_subgroup_dvd_card _
        rw [hR_card] at hlt
        rw [hcard] at hdvd
        have hle8 : Nat.card ↥(R ⊔ Subgroup.zpowers s) ≤ 8 := Nat.le_of_dvd (by decide) hdvd
        have hcases : Nat.card ↥(R ⊔ Subgroup.zpowers s) ∈ ({5, 6, 7, 8} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton]; omega
        simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
        rcases hcases with h5 | h6 | h7 | h8
        · exfalso; rw [h5] at hdvd; norm_num at hdvd
        · exfalso; rw [h6] at hdvd; norm_num at hdvd
        · exfalso; rw [h7] at hdvd; norm_num at hdvd
        · exact h8.trans (hcard.symm.trans (natCard_eq_of_equiv Subgroup.topEquiv.toEquiv).symm)
      have hcomm_Rs : ∀ x ∈ R, ∀ y ∈ Subgroup.zpowers s, Commute x y := by
        intro x hx y hy
        obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
        exact Commute.zpow_zpow hcomm_sr.symm i j
      refine ⟨⟨fun a b ↦ ?_⟩⟩
      let P : Subgroup G :=
        { carrier := {g | ∃ x ∈ R, ∃ y ∈ Subgroup.zpowers s, x * y = g}
          one_mem' := ⟨1, R.one_mem, 1, (Subgroup.zpowers s).one_mem, one_mul 1⟩
          mul_mem' := by
            rintro _ _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ ⟨x₂, hx₂, y₂, hy₂, rfl⟩
            refine ⟨x₁ * x₂, R.mul_mem hx₁ hx₂, y₁ * y₂, (Subgroup.zpowers s).mul_mem hy₁ hy₂, ?_⟩
            calc (x₁ * x₂) * (y₁ * y₂) = x₁ * (x₂ * y₁) * y₂ := by simp only [mul_assoc]
              _ = x₁ * (y₁ * x₂) * y₂ := by rw [(hcomm_Rs x₂ hx₂ y₁ hy₁).eq]
              _ = (x₁ * y₁) * (x₂ * y₂) := by simp only [mul_assoc]
          inv_mem' := by
            rintro _ ⟨x, hx, y, hy, rfl⟩
            refine ⟨x⁻¹, R.inv_mem hx, y⁻¹, (Subgroup.zpowers s).inv_mem hy, ?_⟩
            calc x⁻¹ * y⁻¹ = (y * x)⁻¹ := (mul_inv_rev y x).symm
              _ = (x * y)⁻¹ := by rw [(hcomm_Rs x hx y hy).eq] }
      have hP_top : P = ⊤ := eq_top_iff.mpr fun g _ ↦ by
        have hg : g ∈ R ⊔ Subgroup.zpowers s := hsup.symm ▸ Subgroup.mem_top g
        have hle : R ⊔ Subgroup.zpowers s ≤ P := sup_le
          (fun x hx ↦ ⟨x, hx, 1, (Subgroup.zpowers s).one_mem, mul_one x⟩)
          (fun y hy ↦ ⟨1, R.one_mem, y, hy, one_mul y⟩)
        exact hle hg
      obtain ⟨r₁, hr₁, s₁, hs₁, rfl⟩ := (hP_top.symm ▸ Subgroup.mem_top a : a ∈ P)
      obtain ⟨r₂, hr₂', s₂, hs₂', rfl⟩ := (hP_top.symm ▸ Subgroup.mem_top b : b ∈ P)
      have h12 : Commute r₁ r₂ := by
        obtain ⟨i₁, rfl⟩ := Subgroup.mem_zpowers_iff.mp hr₁
        obtain ⟨i₂, rfl⟩ := Subgroup.mem_zpowers_iff.mp hr₂'
        exact Commute.zpow_zpow rfl i₁ i₂
      have hs12 : Commute s₁ s₂ := by
        obtain ⟨j₁, rfl⟩ := Subgroup.mem_zpowers_iff.mp hs₁
        obtain ⟨j₂, rfl⟩ := Subgroup.mem_zpowers_iff.mp hs₂'
        exact Commute.zpow_zpow rfl j₁ j₂
      calc (r₁ * s₁) * (r₂ * s₂) = r₁ * (s₁ * r₂) * s₂ := by simp only [mul_assoc]
        _ = r₁ * (r₂ * s₁) * s₂ := by rw [(hcomm_Rs r₂ hr₂' s₁ hs₁).symm.eq]
        _ = (r₁ * r₂) * (s₁ * s₂) := by simp only [mul_assoc]
        _ = (r₂ * r₁) * (s₂ * s₁) := by rw [h12.eq, hs12.eq]
        _ = r₂ * (r₁ * s₂) * s₁ := by simp only [mul_assoc]
        _ = r₂ * (s₂ * r₁) * s₁ := by rw [(hcomm_Rs r₁ hr₁ s₂ hs₂').eq]
        _ = (r₂ * s₂) * (r₁ * s₁) := by simp only [mul_assoc]
    · exfalso; apply hr2
      calc r ^ 2 = r * r := sq r
        _ = s⁻¹ * ((s * r * s⁻¹) * (s * r * s⁻¹)) * s := by group
        _ = s⁻¹ * (s * r * s⁻¹) ^ 2 * s := by rw [← sq]
        _ = s⁻¹ * (r ^ 2) ^ 2 * s := by rw [← hconj_m]
        _ = s⁻¹ * r ^ 4 * s := by rw [← pow_mul]
        _ = 1 := by rw [hx4 r]; group
    · have hr3 : r ^ 3 = r⁻¹ := by
        calc r ^ 3 = r ^ 4 * r⁻¹ := by group
          _ = r⁻¹ := by rw [hx4 r, one_mul]
      calc s * r = (s * r * s⁻¹) * s := by group
        _ = r ^ 3 * s := by rw [← hconj_m]
        _ = r⁻¹ * s := by rw [hr3]
  have hrinv_ne : r⁻¹ ≠ r := fun h ↦ hr2 (by
    calc r ^ 2 = r * r := sq r
      _ = r * r⁻¹ := by nth_rw 2 [← h]
      _ = 1 := mul_inv_cancel r)
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hs2_mem
  let t : ℕ := (j % 4).toNat
  have ht_eq : (t : ℤ) = j % 4 := Int.toNat_of_nonneg (Int.emod_nonneg j (by decide))
  have ht_lt : t < 4 := Int.ofNat_lt.mp (ht_eq.symm ▸ Int.emod_lt_of_pos j (by decide))
  have hs2_t : r ^ t = s ^ 2 := by
    have hj_eq : j = (t : ℤ) + 4 * (j / 4) := by
      linarith [Int.emod_add_mul_ediv j 4]
    have hr4 : (r ^ (4 : ℤ)) ^ (j / 4) = 1 := by
      rw [show (4 : ℤ) = ((4 : ℕ) : ℤ) from rfl, zpow_natCast, hx4 r, one_zpow]
    calc r ^ t = r ^ (t : ℤ) := (zpow_natCast r t).symm
      _ = r ^ j := by rw [hj_eq, zpow_add, zpow_mul, zpow_natCast, hr4, mul_one]
      _ = s ^ 2 := hj
  have hrange_eq_top : ∀ (A : Type) [Group A] [Finite A] (φ : A →* G),
      r ∈ φ.range → s ∈ φ.range → φ.range = ⊤ := fun A _ _ φ hr_mem hs_mem ↦ by
    refine subgroup_eq_of_le_of_natCard_eq le_top ?_
    have hR_le : R ≤ φ.range := Subgroup.zpowers_le.mpr hr_mem
    have hlt : Nat.card R < Nat.card φ.range :=
      Subgroup.card_lt_of_lt (lt_of_le_of_ne hR_le fun heq ↦ hsR (heq ▸ hs_mem))
    have hdvd : Nat.card φ.range ∣ Nat.card G := Subgroup.card_subgroup_dvd_card _
    rw [hR_card] at hlt
    rw [hcard] at hdvd
    have hle8 : Nat.card φ.range ≤ 8 := Nat.le_of_dvd (by decide) hdvd
    have hcases : Nat.card φ.range ∈ ({5, 6, 7, 8} : Finset ℕ) := by
      simp only [Finset.mem_insert, Finset.mem_singleton]; omega
    simp only [Finset.mem_insert, Finset.mem_singleton] at hcases
    rcases hcases with h5 | h6 | h7 | h8
    · exfalso; rw [h5] at hdvd; norm_num at hdvd
    · exfalso; rw [h6] at hdvd; norm_num at hdvd
    · exfalso; rw [h7] at hdvd; norm_num at hdvd
    · exact h8.trans (hcard.symm.trans (natCard_eq_of_equiv Subgroup.topEquiv.toEquiv).symm)
  interval_cases t
  · have hs2_one : s ^ 2 = 1 := by simpa using hs2_t.symm
    let φ : DihedralGroup 4 →* G := dihedralFourLiftHom r s (hx4 r) hs2_one hsr
    have hbij := bijective_of_range_eq_top_of_natCard_eq φ
      (by rw [DihedralGroup.nat_card, hcard])
      (hrange_eq_top (DihedralGroup 4) φ
        ⟨.r 1, (dihedralFourLiftHom_r r s (hx4 r) hs2_one hsr 1).trans (by
          let _ : Fact (1 < 4) := ⟨by decide⟩
          change r ^ (1 : ZMod 4).val = r; rw [ZMod.val_one, pow_one])⟩
        ⟨.sr 0, (dihedralFourLiftHom_sr r s (hx4 r) hs2_one hsr 0).trans (by
          rw [neg_zero, ZMod.val_zero, pow_zero, one_mul])⟩)
    exact Or.inl ⟨(MulEquiv.ofBijective φ hbij).symm⟩
  · exfalso; apply hrinv_ne
    have hcomm_sr : s * r = r * s := by
      rw [pow_one] at hs2_t; rw [hs2_t]; exact (Commute.self_pow s 2).eq
    calc r⁻¹ = (r⁻¹ * s) * s⁻¹ := (mul_inv_cancel_right _ _).symm
      _ = (s * r) * s⁻¹ := by rw [← hsr]
      _ = (r * s) * s⁻¹ := by rw [hcomm_sr]
      _ = r := mul_inv_cancel_right _ _
  · have hs2_r2 : r ^ 2 = s ^ 2 := hs2_t
    let φ : QuaternionGroup 2 →* G := QuaternionGroup.liftHom (c := r) (x := s) (hx4 r) hs2_r2.symm
      (by calc s * r * s⁻¹ = (r⁻¹ * s) * s⁻¹ := by rw [hsr]
        _ = r⁻¹ := mul_inv_cancel_right _ _)
    have hbij := bijective_of_range_eq_top_of_natCard_eq φ
      (by rw [QuaternionGroup.nat_card, hcard])
      (hrange_eq_top (QuaternionGroup 2) φ
        ⟨.a 1, QuaternionGroup.liftHom_a_one _ _ _⟩
        ⟨.xa 0, QuaternionGroup.liftHom_xa_zero _ _ _⟩)
    exact Or.inr ⟨(MulEquiv.ofBijective φ hbij).symm⟩
  · exfalso; apply hrinv_ne
    have hs2_rinv : r⁻¹ = s ^ 2 := by
      calc r⁻¹ = r ^ 4 * r⁻¹ := by rw [hx4 r, one_mul]
        _ = r ^ 3 := by group
        _ = s ^ 2 := hs2_t
    have hcomm_sr : s * r = r * s := by
      have hcomm_inv : Commute s r⁻¹ := by
        rw [hs2_rinv]; exact Commute.self_pow s 2
      exact (Commute.inv_right_iff.mp hcomm_inv).eq
    calc r⁻¹ = (r⁻¹ * s) * s⁻¹ := (mul_inv_cancel_right _ _).symm
      _ = (s * r) * s⁻¹ := by rw [← hsr]
      _ = (r * s) * s⁻¹ := by rw [hcomm_sr]
      _ = r := mul_inv_cancel_right _ _

end BaseCaseTwo

/-! ### 2. Symplectic Hyperbolic Splitting of Extraspecial $p$-Groups -/

section HyperbolicSplit

@[instance_reducible]
private def quotientCenterAddCommGroup {p : ℕ} {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) : AddCommGroup (Additive (G ⧸ Subgroup.center G)) :=
  { add_comm := fun a b ↦ Additive.toMul.injective <| by
      have := hG.isMulCommutative_quotient_center; exact mul_comm' a.toMul b.toMul }

@[instance_reducible]
private def quotientCenterModule {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) :
    let _ := quotientCenterAddCommGroup hG
    Module (ZMod p) (Additive (G ⧸ Subgroup.center G)) :=
  let _ := quotientCenterAddCommGroup hG
  AddCommGroup.zmodModule fun x ↦ Additive.toMul.injective <| by
    change Additive.toMul (p • x) = 1
    rw [toMul_nsmul, hG.quotient_center_pow_prime_eq_one]

private noncomputable def buildQuotientBilin {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) {z : G} (hz : z ∈ Subgroup.center G) (hz1 : z ≠ 1) :
    let _ := quotientCenterAddCommGroup hG
    let _ := quotientCenterModule hG
    LinearMap.BilinForm (ZMod p) (Additive (G ⧸ Subgroup.center G)) := by
  let _ := quotientCenterAddCommGroup hG; let _ := quotientCenterModule hG
  let f : Additive (G ⧸ Subgroup.center G) → Additive (G ⧸ Subgroup.center G) → ZMod p :=
    fun u v ↦ hG.commutatorForm hz hz1 u v
  have hB_eq := hG.commutatorForm_eq_iff hz hz1
  have hB_pow := hG.pow_commutatorForm_val hz hz1
  obtain ⟨hP, hΦ, hZ, _⟩ := isExtraspecialPGroup_iff.mp hG
  have hzp : z ^ p = 1 := hP.pow_prime_eq_one_of_mem_center hΦ hZ hz
  have hlift : ∀ u : Additive (G ⧸ Subgroup.center G),
      ∃ x : G, u = Additive.ofMul (x : G ⧸ Subgroup.center G) := fun u ↦ by
    obtain ⟨x, hx⟩ := QuotientGroup.mk_surjective u.toMul
    exact ⟨x, (ofMul_toMul u).symm.trans (congrArg Additive.ofMul hx.symm)⟩
  have hpow_zmod : ∀ (a b : ZMod p), z ^ (a + b).val = z ^ a.val * z ^ b.val := fun a b ↦ by
    rw [← pow_add, ZMod.val_add]
    conv_rhs => rw [← Nat.div_add_mod (a.val + b.val) p, pow_add, pow_mul, hzp, one_pow, one_mul]
  have hpow_mul : ∀ (c a : ZMod p), z ^ (c * a).val = (z ^ a.val) ^ c.val := fun c a ↦ by
    rw [← pow_mul, mul_comm a.val c.val, ZMod.val_mul]
    conv_rhs => rw [← Nat.div_add_mod (c.val * a.val) p, pow_add, pow_mul, hzp, one_pow, one_mul]
  have hsmul_mk : ∀ (c : ZMod p) (x : G),
      c • Additive.ofMul (x : G ⧸ Subgroup.center G) =
        Additive.ofMul ((x ^ c.val : G) : G ⧸ Subgroup.center G) := fun c x ↦
    Additive.toMul.injective <| by
      conv_lhs => rw [← ZMod.natCast_zmod_val c, Nat.cast_smul_eq_nsmul]
      rw [toMul_nsmul, toMul_ofMul, toMul_ofMul, QuotientGroup.mk_pow]
  exact LinearMap.mk₂ (ZMod p) f
    (fun u₁ u₂ v ↦ by
      obtain ⟨x₁, rfl⟩ := hlift u₁; obtain ⟨x₂, rfl⟩ := hlift u₂; obtain ⟨y, rfl⟩ := hlift v
      change f (Additive.ofMul ((x₁ * x₂ : G) : G ⧸ Subgroup.center G)) _ = _
      rw [hB_eq, hpow_zmod, hB_pow, hB_pow]
      exact commutatorElement_mul_left_of_commutator_le_center hZ.le x₁ x₂ y)
    (fun c u v ↦ by
      obtain ⟨x, rfl⟩ := hlift u; obtain ⟨y, rfl⟩ := hlift v
      rw [hsmul_mk, smul_eq_mul, hB_eq, hpow_mul, hB_pow]
      exact commutatorElement_pow_left_of_commutator_le_center hZ.le x y c.val)
    (fun u v₁ v₂ ↦ by
      obtain ⟨x, rfl⟩ := hlift u; obtain ⟨y₁, rfl⟩ := hlift v₁; obtain ⟨y₂, rfl⟩ := hlift v₂
      change f _ (Additive.ofMul ((y₁ * y₂ : G) : G ⧸ Subgroup.center G)) = _
      rw [hB_eq, hpow_zmod, hB_pow, hB_pow]
      exact commutatorElement_mul_right_of_commutator_le_center hZ.le x y₁ y₂)
    (fun c u v ↦ by
      obtain ⟨x, rfl⟩ := hlift u; obtain ⟨y, rfl⟩ := hlift v
      rw [hsmul_mk, smul_eq_mul, hB_eq, hpow_mul, hB_pow]
      exact commutatorElement_pow_right_of_commutator_le_center hZ.le x y c.val)

private def comapSubmodule {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G)
    (W : let _ := quotientCenterAddCommGroup hG; let _ := quotientCenterModule hG
      Submodule (ZMod p) (Additive (G ⧸ Subgroup.center G))) : Subgroup G :=
  let _ := quotientCenterAddCommGroup hG
  let _ := quotientCenterModule hG
  { carrier := {g : G | Additive.ofMul (g : G ⧸ Subgroup.center G) ∈ W}
    mul_mem' := fun ha hb ↦ by
      change Additive.ofMul (QuotientGroup.mk (_ * _)) ∈ W
      rw [QuotientGroup.mk_mul]; exact W.add_mem ha hb
    one_mem' := by
      change Additive.ofMul (QuotientGroup.mk (1 : G)) ∈ W
      rw [QuotientGroup.mk_one]; exact W.zero_mem
    inv_mem' := fun ha ↦ by
      change Additive.ofMul (QuotientGroup.mk _⁻¹) ∈ W
      rw [QuotientGroup.mk_inv]; exact W.neg_mem ha }

private lemma center_comapSubmodule {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) {z : G} (hz : z ∈ Subgroup.center G) (hz1 : z ≠ 1)
    (W : let _ := quotientCenterAddCommGroup hG; let _ := quotientCenterModule hG
      Submodule (ZMod p) (Additive (G ⧸ Subgroup.center G)))
    (hnd : let _ := quotientCenterAddCommGroup hG; let _ := quotientCenterModule hG
      ∀ w ∈ W, (∀ w' ∈ W, buildQuotientBilin hG hz hz1 w w' = 0) → w = 0) :
    Subgroup.center (comapSubmodule hG W) =
      (Subgroup.center G).subgroupOf (comapSubmodule hG W) := by
  let _ := quotientCenterAddCommGroup hG
  let _ := quotientCenterModule hG
  ext k; constructor
  · intro hk
    have hw0 : Additive.ofMul (k.1 : G ⧸ Subgroup.center G) = 0 := by
      refine hnd _ k.2 fun w' hw' ↦ ?_
      obtain ⟨y, hy_mk⟩ := QuotientGroup.mk_surjective (Additive.toMul w')
      have hw'_eq := (ofMul_toMul w').symm.trans (congrArg Additive.ofMul hy_mk.symm)
      have hyL : y ∈ comapSubmodule hG W := by
        change Additive.ofMul (y : G ⧸ Subgroup.center G) ∈ W
        exact hw'_eq ▸ hw'
      have hcomm : (k : G) * y = y * (k : G) :=
        congrArg Subtype.val (Subgroup.mem_center_iff.mp hk ⟨y, hyL⟩).symm
      rw [hw'_eq]
      exact (hG.commutatorForm_eq_iff hz hz1 k.1 y 0).mpr (by
        rw [ZMod.val_zero, pow_zero]; exact commutatorElement_eq_one_iff_mul_comm.mpr hcomm)
    have hq1 : (k.1 : G ⧸ Subgroup.center G) = 1 := Additive.ofMul.injective hw0
    exact (QuotientGroup.eq_one_iff k.1).mp hq1
  · intro hk; exact Subgroup.mem_center_iff.mpr fun y ↦
      Subtype.ext (Subgroup.mem_center_iff.mp hk y.1)

private lemma isExtraspecialPGroup_of_nondegenerate_comap {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hG : IsExtraspecialPGroup p G)
    {z : G} (hz : z ∈ Subgroup.center G) (hz1 : z ≠ 1)
    (W : let _ := quotientCenterAddCommGroup hG; let _ := quotientCenterModule hG
      Submodule (ZMod p) (Additive (G ⧸ Subgroup.center G)))
    (hnd : let _ := quotientCenterAddCommGroup hG; let _ := quotientCenterModule hG
      ∀ w ∈ W, (∀ w' ∈ W, buildQuotientBilin hG hz hz1 w w' = 0) → w = 0)
    (hnt : let _ := quotientCenterAddCommGroup hG; let _ := quotientCenterModule hG
      Nontrivial ↥W) :
    IsExtraspecialPGroup p (comapSubmodule hG W) := by
  let _ := quotientCenterAddCommGroup hG
  let _ := quotientCenterModule hG
  obtain ⟨hP, hΦ, hZ, hZcard⟩ := isExtraspecialPGroup_iff.mp hG
  have hp : p.Prime := Fact.out
  let L := comapSubmodule hG W
  have hZ_le_L : Subgroup.center G ≤ L := fun w hw ↦ by
    change Additive.ofMul (QuotientGroup.mk w) ∈ W
    rw [(QuotientGroup.eq_one_iff w).mpr hw]; exact W.zero_mem
  have hL_center : Subgroup.center L = (Subgroup.center G).subgroupOf L :=
    center_comapSubmodule hG hz hz1 W hnd
  have hL_center_card : Nat.card ↥(Subgroup.center L) = p := by
    rw [hL_center]
    have heq := natCard_eq_of_equiv
      (Subgroup.equivMapOfInjective ((Subgroup.center G).subgroupOf L) L.subtype
        L.subtype_injective).toEquiv
    rwa [Subgroup.map_subgroupOf_eq_of_le hZ_le_L, hZcard] at heq
  have hL_comm_le : commutator L ≤ Subgroup.center L := by
    rw [_root_.commutator_def, Subgroup.commutator_le]; intro a _ b _; rw [hL_center]
    exact hZ.le (_root_.commutator_def G ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a.1) (Subgroup.mem_top b.1))
  have hL_noncomm : ¬ IsMulCommutative L := fun hcomm ↦ by
    obtain ⟨w, hw0⟩ := exists_ne (0 : ↥W)
    refine hw0 (Subtype.ext (hnd w.1 w.2 fun w' hw' ↦ ?_))
    obtain ⟨x, hx_mk⟩ := QuotientGroup.mk_surjective (Additive.toMul w.1)
    obtain ⟨y, hy_mk⟩ := QuotientGroup.mk_surjective (Additive.toMul w')
    have hw_eq := (ofMul_toMul w.1).symm.trans (congrArg Additive.ofMul hx_mk.symm)
    have hw'_eq := (ofMul_toMul w').symm.trans (congrArg Additive.ofMul hy_mk.symm)
    have hxL : x ∈ L := by
      change Additive.ofMul (x : G ⧸ Subgroup.center G) ∈ W
      exact hw_eq ▸ w.2
    have hyL : y ∈ L := by
      change Additive.ofMul (y : G ⧸ Subgroup.center G) ∈ W
      exact hw'_eq ▸ hw'
    have hxy : x * y = y * x := congrArg Subtype.val
      (@mul_comm' L _ hcomm ⟨x, hxL⟩ ⟨y, hyL⟩)
    rw [hw_eq, hw'_eq]
    exact (hG.commutatorForm_eq_iff hz hz1 x y 0).mpr (by
      rw [ZMod.val_zero, pow_zero]; exact commutatorElement_eq_one_iff_mul_comm.mpr hxy)
  have hL_comm_ne_bot : commutator L ≠ ⊥ := fun hbot ↦
    hL_noncomm ⟨⟨fun a b ↦ commutatorElement_eq_one_iff_mul_comm.mp <| Subgroup.mem_bot.mp <|
      hbot ▸ _root_.commutator_def L ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)⟩⟩
  have hL_comm_eq_center : commutator L = Subgroup.center L := by
    have hdvd := Subgroup.card_dvd_of_le hL_comm_le; rw [hL_center_card] at hdvd
    have hcard_c : Nat.card ↥(commutator L) = p := (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left
      fun h1 ↦ hL_comm_ne_bot (Subgroup.eq_bot_of_card_eq _ h1)
    exact Subgroup.eq_of_le_of_card_ge hL_comm_le (by rw [hL_center_card, hcard_c])
  have hL_P : IsPGroup p L := hP.to_subgroup L
  have hL_frat : frattini L = commutator L := by
    rw [hL_P.frattini_eq_top_agemo_sup_commutator, sup_eq_right]
    refine Subgroup.agemo_le_iff.mpr fun x _ ↦ ?_
    rw [pow_one, hL_comm_eq_center, hL_center]
    have hx_ag : x.1 ^ p ^ 1 ∈ (⊤ : Subgroup G).agemo p 1 :=
      Subgroup.pow_mem_agemo (p := p) (k := 1) (Subgroup.mem_top x.1)
    rw [pow_one] at hx_ag
    exact hZ.le (hΦ.le (hP.top_agemo_one_le_frattini hx_ag))
  exact isExtraspecialPGroup_iff.mpr ⟨hL_P, hL_frat, hL_comm_eq_center, hL_center_card⟩

/-- Any finite extraspecial $p$-group of order $p^{2(m+1)+1}$ ($m \ge 1$) decomposes as a central
product $H \circ_\theta K$ of extraspecial $p$-subgroups of orders $p^3$ and $p^{2m+1}$. -/
theorem exists_centralProduct_split_of_isExtraspecialPGroup {p m : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] [Finite G] (hG : IsExtraspecialPGroup p G)
    (hm : 1 ≤ m) (hcard : Nat.card G = p ^ (2 * (m + 1) + 1)) :
    ∃ (H K : Subgroup G) (θ : ↥(Subgroup.center H) ≃* ↥(Subgroup.center K)),
      IsExtraspecialPGroup p H ∧ Nat.card H = p ^ 3 ∧
      IsExtraspecialPGroup p K ∧ Nat.card K = p ^ (2 * m + 1) ∧
      Nonempty (G ≃* Group.CentralProduct
        (le_refl (Subgroup.center H)) (le_refl (Subgroup.center K)) θ) := by
  let _ := quotientCenterAddCommGroup hG; let _ := quotientCenterModule hG
  have : Finite ↥(Subgroup.center G) := hG.finite_center
  obtain ⟨_, _, _, hZcard⟩ := isExtraspecialPGroup_iff.mp hG
  have hp : p.Prime := Fact.out
  have : Nontrivial ↥(Subgroup.center G) :=
    Finite.one_lt_card_iff_nontrivial.mp (hZcard.symm ▸ hp.one_lt)
  obtain ⟨z₀, hz₀⟩ := exists_ne (1 : Subgroup.center G)
  have hz1 : (z₀ : G) ≠ 1 := fun h ↦ hz₀ (Subtype.ext h)
  let B := buildQuotientBilin hG z₀.2 hz1
  have hB_alt : B.IsAlt := fun u ↦ hG.isAlt_commutatorForm z₀.2 hz1 u
  have hB_nd : B.Nondegenerate :=
    ⟨fun u hu ↦ ((hG.nondegenerate_commutatorForm z₀.2 hz1).1 u hu).trans
       ((hG.nondegenerate_commutatorForm z₀.2 hz1).1 0 (fun y ↦ by
         change B 0 y = 0; rw [map_zero]; rfl)).symm,
     fun v hv ↦ ((hG.nondegenerate_commutatorForm z₀.2 hz1).2 v hv).trans
       ((hG.nondegenerate_commutatorForm z₀.2 hz1).2 0 (fun x ↦ by
         change B x 0 = 0; exact map_zero (B x))).symm⟩
  have hfinrank_V : Module.finrank (ZMod p) (Additive (G ⧸ Subgroup.center G)) = 2 * (m + 1) := by
    have hq_mul := (Subgroup.center G).card_mul_index
    rw [hZcard, hcard, Subgroup.index_eq_card, pow_succ, mul_comm] at hq_mul
    have hq_card : Nat.card (G ⧸ Subgroup.center G) = p ^ (2 * (m + 1)) :=
      Nat.mul_right_cancel hp.pos hq_mul
    have hV_card : Nat.card (G ⧸ Subgroup.center G) =
        p ^ Module.finrank (ZMod p) (Additive (G ⧸ Subgroup.center G)) := by
      rw [← natCard_eq_of_equiv Additive.toMul, Module.natCard_eq_pow_finrank (K := ZMod p),
        Nat.card_zmod]
    exact Nat.pow_right_injective hp.two_le (hV_card.symm.trans hq_card)
  have hfinrank_pos : 0 < Module.finrank (ZMod p) (Additive (G ⧸ Subgroup.center G)) := by omega
  have : Nontrivial (Additive (G ⧸ Subgroup.center G)) :=
    Module.finrank_pos_iff.mp hfinrank_pos
  obtain ⟨u, hu0⟩ := exists_ne (0 : Additive (G ⧸ Subgroup.center G))
  have hv'_ex : ∃ v', B u v' ≠ 0 := by
    by_contra h; push Not at h; exact hu0 (hB_nd.1 u h)
  obtain ⟨v', hv'⟩ := hv'_ex
  let v : Additive (G ⧸ Subgroup.center G) := (B u v')⁻¹ • v'
  have hB_uv : B u v = 1 := by
    simp only [v, map_smul, smul_eq_mul]; exact inv_mul_cancel₀ hv'
  have hB_uu : B u u = 0 := hB_alt u
  have hB_vv : B v v = 0 := hB_alt v
  have hB_vu : B v u = -1 := by
    have h0 : B (u + v) (u + v) = 0 := hB_alt (u + v)
    rw [B.map_add, LinearMap.add_apply, (B u).map_add, (B v).map_add,
      hB_uu, hB_uv, hB_vv, zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_right h0
  let π : G →* G ⧸ Subgroup.center G := QuotientGroup.mk' (Subgroup.center G)
  let P : Submodule (ZMod p) (Additive (G ⧸ Subgroup.center G)) := Submodule.span (ZMod p) {u, v}
  let W : Submodule (ZMod p) (Additive (G ⧸ Subgroup.center G)) :=
    { carrier := {w | B u w = 0 ∧ B v w = 0}
      add_mem' := fun ha hb ↦ ⟨by rw [(B u).map_add, ha.1, hb.1, add_zero],
        by rw [(B v).map_add, ha.2, hb.2, add_zero]⟩
      zero_mem' := ⟨(B u).map_zero, (B v).map_zero⟩
      smul_mem' := fun c _ ha ↦ ⟨by rw [(B u).map_smul, ha.1, smul_zero],
        by rw [(B v).map_smul, ha.2, smul_zero]⟩ }
  have hPW_orth : ∀ x ∈ P, ∀ w ∈ W, B x w = 0 := by
    intro x hx w hw
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hx
    rw [B.map_add, B.map_smul, B.map_smul, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.smul_apply, hw.1, hw.2, smul_zero, smul_zero, add_zero]
  have hPW_disj : Disjoint P W := by
    rw [Submodule.disjoint_def]; intro x hxP hxW
    obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hxP
    have h1 : b = 0 := by
      have h := hxW.1
      rw [(B u).map_add, (B u).map_smul, (B u).map_smul, hB_uu, hB_uv,
        smul_eq_mul, mul_zero, zero_add, smul_eq_mul, mul_one] at h
      exact h
    have h2 : a = 0 := by
      have h := hxW.2
      rw [(B v).map_add, (B v).map_smul, (B v).map_smul, hB_vu, hB_vv,
        smul_eq_mul, mul_neg, mul_one, smul_eq_mul, mul_zero, add_zero, neg_eq_zero] at h
      exact h
    rw [h1, h2, zero_smul, zero_smul, add_zero]
  have hPW_sup : P ⊔ W = ⊤ := by
    rw [eq_top_iff]; intro x _
    let p₀ : Additive (G ⧸ Subgroup.center G) := (-B v x) • u + (B u x) • v
    let w₀ : Additive (G ⧸ Subgroup.center G) := x - p₀
    have hp₀_mem : p₀ ∈ P := by
      dsimp only [p₀]
      exact P.add_mem
        (P.smul_mem _ (Submodule.subset_span (Set.mem_insert u {v})))
        (P.smul_mem _ (Submodule.subset_span (Set.mem_insert_of_mem u rfl)))
    have hw₀_mem : w₀ ∈ W := ⟨by
      simp only [w₀, p₀, map_sub, map_add, map_smul, hB_uu, hB_uv, smul_eq_mul, mul_zero,
        zero_add, mul_one, sub_self], by
      simp only [w₀, p₀, map_sub, map_add, map_smul, hB_vu, hB_vv, smul_eq_mul, mul_neg,
        mul_one, neg_neg, mul_zero, add_zero, sub_self]⟩
    have hx_eq : p₀ + w₀ = x := add_sub_cancel p₀ x
    rw [← hx_eq]
    exact Submodule.add_mem_sup hp₀_mem hw₀_mem
  have hfinrank_P : Module.finrank (ZMod p) P = 2 := by
    have hli : LinearIndependent (ZMod p) ![u, v] := by
      rw [Fintype.linearIndependent_iff]; intro g hg
      have h1 : B u (∑ i : Fin 2, g i • ![u, v] i) = 0 := by rw [hg, map_zero]
      have h2 : B v (∑ i : Fin 2, g i • ![u, v] i) = 0 := by rw [hg, map_zero]
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_smul,
        hB_uu, hB_uv, hB_vu, hB_vv, smul_eq_mul, mul_zero, zero_add, mul_one, mul_neg,
        add_zero, neg_eq_zero] at h1 h2
      intro i; fin_cases i <;> assumption
    have hspan : Submodule.span (ZMod p) (Set.range ![u, v]) = P := by
      congr 1; ext x; simp [or_comm]
    rw [← hspan, finrank_span_eq_card hli, Fintype.card_fin]
  have hfinrank_W : Module.finrank (ZMod p) W = 2 * m := by
    have hdim := Submodule.finrank_sup_add_finrank_inf_eq P W
    rw [hPW_sup, finrank_top, hfinrank_V, hPW_disj.eq_bot, finrank_bot, hfinrank_P] at hdim
    omega
  have hP_pos : 0 < Module.finrank (ZMod p) P := by omega
  have hW_pos : 0 < Module.finrank (ZMod p) W := by omega
  have hP_nt : Nontrivial ↥P := Module.finrank_pos_iff.mp hP_pos
  have hW_nt : Nontrivial ↥W := Module.finrank_pos_iff.mp hW_pos
  have hP_nd : ∀ x ∈ P, (∀ x' ∈ P, B x x' = 0) → x = 0 := fun x hx h0 ↦ by
    refine hB_nd.1 x fun y ↦ ?_
    have hy : y ∈ P ⊔ W := hPW_sup.symm ▸ Submodule.mem_top
    obtain ⟨p₁, hp₁, w₁, hw₁, rfl⟩ := Submodule.mem_sup.mp hy
    rw [(B x).map_add, h0 p₁ hp₁, hPW_orth x hx w₁ hw₁, add_zero]
  have hW_nd : ∀ w ∈ W, (∀ w' ∈ W, B w w' = 0) → w = 0 := fun w hw h0 ↦ by
    refine hB_nd.1 w fun y ↦ ?_
    have hy : y ∈ P ⊔ W := hPW_sup.symm ▸ Submodule.mem_top
    obtain ⟨p₁, hp₁, w₁, hw₁, rfl⟩ := Submodule.mem_sup.mp hy
    rw [(B w).map_add, hB_alt.isRefl p₁ w (hPW_orth p₁ hp₁ w hw), h0 w₁ hw₁, add_zero]
  let H := comapSubmodule hG P
  let K := comapSubmodule hG W
  have hH_esp : IsExtraspecialPGroup p H := isExtraspecialPGroup_of_nondegenerate_comap hG z₀.2 hz1
    P hP_nd hP_nt
  have hK_esp : IsExtraspecialPGroup p K := isExtraspecialPGroup_of_nondegenerate_comap hG z₀.2 hz1
    W hW_nd hW_nt
  have hZ_le_H : Subgroup.center G ≤ H := fun w hw ↦ by
    change Additive.ofMul (w : G ⧸ Subgroup.center G) ∈ P
    rw [(QuotientGroup.eq_one_iff w).mpr hw]; exact P.zero_mem
  have hZ_le_K : Subgroup.center G ≤ K := fun w hw ↦ by
    change Additive.ofMul (w : G ⧸ Subgroup.center G) ∈ W
    rw [(QuotientGroup.eq_one_iff w).mpr hw]; exact W.zero_mem
  have hH_card : Nat.card H = p ^ 3 := by
    let πH : H →* G ⧸ Subgroup.center G := π.comp H.subtype
    have hker : πH.ker = (Subgroup.center G).subgroupOf H := by
      ext h
      simp only [πH, π, MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply,
        QuotientGroup.coe_mk', Subgroup.coe_subtype, Subgroup.mem_subgroupOf]
      exact QuotientGroup.eq_one_iff h.1
    have hker_card : Nat.card πH.ker = p := by
      rw [hker]
      have heq := natCard_eq_of_equiv
        (Subgroup.equivMapOfInjective ((Subgroup.center G).subgroupOf H) H.subtype
          H.subtype_injective).toEquiv
      rwa [Subgroup.map_subgroupOf_eq_of_le hZ_le_H, hZcard] at heq
    let eRange : ↥πH.range ≃ ↥P :=
      { toFun := fun q ↦ ⟨Additive.ofMul q.1, by
          obtain ⟨⟨g, hg⟩, hq⟩ := q.2
          change Additive.ofMul (π g) ∈ P at hg
          rw [← hq]; exact hg⟩
        invFun := fun w ↦ ⟨Additive.toMul w.1, by
          obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul w.1)
          have hw_eq : (w : Additive (G ⧸ Subgroup.center G)) = Additive.ofMul (π g) :=
            (ofMul_toMul w.1).symm.trans (congrArg Additive.ofMul hg.symm)
          have hgH : g ∈ H := by
            change Additive.ofMul (π g) ∈ P
            rw [← hw_eq]; exact w.2
          exact ⟨⟨g, hgH⟩, hg⟩⟩
        left_inv := fun q ↦ Subtype.ext (toMul_ofMul q.1)
        right_inv := fun w ↦ Subtype.ext (ofMul_toMul w.1) }
    have hrange_card : Nat.card πH.range = p ^ 2 := by
      rw [natCard_eq_of_equiv eRange, Module.natCard_eq_pow_finrank (K := ZMod p),
        Nat.card_zmod, hfinrank_P]
    have hmul := πH.ker.card_mul_index
    rw [Subgroup.index_eq_card,
      natCard_eq_of_equiv (QuotientGroup.quotientKerEquivRange πH).toEquiv,
      hker_card, hrange_card] at hmul
    rw [← hmul, mul_comm, ← pow_succ]
  have hK_card : Nat.card K = p ^ (2 * m + 1) := by
    let πK : K →* G ⧸ Subgroup.center G := π.comp K.subtype
    have hker : πK.ker = (Subgroup.center G).subgroupOf K := by
      ext k
      simp only [πK, π, MonoidHom.mem_ker, MonoidHom.coe_comp, Function.comp_apply,
        QuotientGroup.coe_mk', Subgroup.coe_subtype, Subgroup.mem_subgroupOf]
      exact QuotientGroup.eq_one_iff k.1
    have hker_card : Nat.card πK.ker = p := by
      rw [hker]
      have heq := natCard_eq_of_equiv
        (Subgroup.equivMapOfInjective ((Subgroup.center G).subgroupOf K) K.subtype
          K.subtype_injective).toEquiv
      rwa [Subgroup.map_subgroupOf_eq_of_le hZ_le_K, hZcard] at heq
    let eRange : ↥πK.range ≃ ↥W :=
      { toFun := fun q ↦ ⟨Additive.ofMul q.1, by
          obtain ⟨⟨g, hg⟩, hq⟩ := q.2
          change Additive.ofMul (π g) ∈ W at hg
          rw [← hq]; exact hg⟩
        invFun := fun w ↦ ⟨Additive.toMul w.1, by
          obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective (Additive.toMul w.1)
          have hw_eq : (w : Additive (G ⧸ Subgroup.center G)) = Additive.ofMul (π g) :=
            (ofMul_toMul w.1).symm.trans (congrArg Additive.ofMul hg.symm)
          have hgK : g ∈ K := by
            change Additive.ofMul (π g) ∈ W
            rw [← hw_eq]; exact w.2
          exact ⟨⟨g, hgK⟩, hg⟩⟩
        left_inv := fun q ↦ Subtype.ext (toMul_ofMul q.1)
        right_inv := fun w ↦ Subtype.ext (ofMul_toMul w.1) }
    have hrange_card : Nat.card πK.range = p ^ (2 * m) := by
      rw [natCard_eq_of_equiv eRange, Module.natCard_eq_pow_finrank (K := ZMod p),
        Nat.card_zmod, hfinrank_W]
    have hmul := πK.ker.card_mul_index
    rw [Subgroup.index_eq_card,
      natCard_eq_of_equiv (QuotientGroup.quotientKerEquivRange πK).toEquiv,
      hker_card, hrange_card] at hmul
    rw [← hmul, mul_comm, ← pow_succ]
  have hcomm_HK : ∀ (h : H) (k : K), Commute (h : G) (k : G) := fun h k ↦ by
    refine commutatorElement_eq_one_iff_mul_comm.mp ?_
    have h0 : hG.commutatorForm z₀.2 hz1
        (Additive.ofMul (h.1 : G ⧸ Subgroup.center G))
        (Additive.ofMul (k.1 : G ⧸ Subgroup.center G)) = 0 := hPW_orth _ h.2 _ k.2
    exact ((hG.commutatorForm_eq_iff z₀.2 hz1 h.1 k.1 0).mp h0).trans (by simp)
  have hHK_sup : H ⊔ K = ⊤ := by
    rw [eq_top_iff]; intro g _
    have hg : Additive.ofMul (π g) ∈ P ⊔ W :=
      hPW_sup.symm ▸ Submodule.mem_top
    obtain ⟨p₁, hp₁, w₁, hw₁, hsum⟩ := Submodule.mem_sup.mp hg
    obtain ⟨h, hh⟩ := QuotientGroup.mk_surjective (Additive.toMul p₁)
    have hh_mem : h ∈ H := by
      change Additive.ofMul (π h) ∈ P
      rw [show π h = Additive.toMul p₁ from hh, ofMul_toMul]; exact hp₁
    have hp₁_eq : p₁ = Additive.ofMul (π h) :=
      (ofMul_toMul p₁).symm.trans (congrArg Additive.ofMul hh.symm)
    have hgh_mem : h⁻¹ * g ∈ K := by
      change Additive.ofMul (π (h⁻¹ * g)) ∈ W
      have hstep : Additive.ofMul (π (h⁻¹ * g)) =
          -(Additive.ofMul (π h)) + Additive.ofMul (π g) := by
        rw [map_mul, map_inv]; rfl
      rw [hstep, ← hp₁_eq, ← hsum, neg_add_cancel_left]
      exact hw₁
    rw [← mul_inv_cancel_left h g]
    exact Subgroup.mul_mem_sup hh_mem hgh_mem
  have hZH_eq : Subgroup.center H = (Subgroup.center G).subgroupOf H :=
    center_comapSubmodule hG z₀.2 hz1 P hP_nd
  have hZK_eq : Subgroup.center K = (Subgroup.center G).subgroupOf K :=
    center_comapSubmodule hG z₀.2 hz1 W hW_nd
  let eH_Z : ↥(Subgroup.center G) ≃* ↥(Subgroup.center H) :=
    { toFun := fun w ↦ ⟨⟨w.1, hZ_le_H w.2⟩, (SetLike.ext_iff.mp hZH_eq ⟨w.1, hZ_le_H w.2⟩).mpr w.2⟩
      invFun := fun z ↦ ⟨z.1.1, (SetLike.ext_iff.mp hZH_eq z.1).mp z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let eK_Z : ↥(Subgroup.center G) ≃* ↥(Subgroup.center K) :=
    { toFun := fun w ↦ ⟨⟨w.1, hZ_le_K w.2⟩, (SetLike.ext_iff.mp hZK_eq ⟨w.1, hZ_le_K w.2⟩).mpr w.2⟩
      invFun := fun z ↦ ⟨z.1.1, (SetLike.ext_iff.mp hZK_eq z.1).mp z.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  let θ : ↥(Subgroup.center H) ≃* ↥(Subgroup.center K) := eH_Z.symm.trans eK_Z
  have h1_coe : ∀ w : Subgroup.center G, ((eH_Z w : H) : G) = (w : G) := fun _ ↦ rfl
  have h2_coe : ∀ w : Subgroup.center G, ((eK_Z w : K) : G) = (w : G) := fun _ ↦ rfl
  let ψ := centralProductLiftHom (le_refl (Subgroup.center H)) (le_refl (Subgroup.center K)) θ
    H.subtype K.subtype hcomm_HK (fun z ↦ by
      have hz_eq : ((eH_Z (eH_Z.symm z) : H) : G) = ((eK_Z (eH_Z.symm z) : K) : G) :=
        (h1_coe (eH_Z.symm z)).trans (h2_coe (eH_Z.symm z)).symm
      simpa [θ] using hz_eq)
  have hψ_surj : Function.Surjective ψ := MonoidHom.range_eq_top.mp <|
    le_antisymm le_top <| hHK_sup ▸ sup_le
      (fun h hh ↦ ⟨Group.CentralProduct.inl _ _ θ ⟨h, hh⟩,
        centralProductLiftHom_inl _ _ _ _ _ _ _ _⟩)
      (fun k hk ↦ ⟨Group.CentralProduct.inr _ _ θ ⟨k, hk⟩,
        centralProductLiftHom_inr _ _ _ _ _ _ _ _⟩)
  have hcp_card : Nat.card (Group.CentralProduct
      (le_refl (Subgroup.center H)) (le_refl (Subgroup.center K)) θ) = Nat.card G := by
    rw [Group.CentralProduct.natCard_of_isExtraspecialPGroup hH_esp, hH_card, hK_card, hcard,
      ← pow_add, show 3 + (2 * m + 1) = (2 * (m + 1) + 1) + 1 by omega, pow_succ,
      Nat.mul_div_cancel _ hp.pos]
  have hbij :=
    bijective_of_range_eq_top_of_natCard_eq ψ hcp_card (MonoidHom.range_eq_top.mpr hψ_surj)
  exact ⟨H, K, θ, hH_esp, hH_card, hK_esp, hK_card, ⟨(MulEquiv.ofBijective ψ hbij).symm⟩⟩

end HyperbolicSplit

/-! ### 3. Inductive Central-Product Combining Equivalences -/

section InductiveCombining

private noncomputable def d8PowCentralD8MulEquiv (m : ℕ)
    (θ : ↥(Subgroup.center (D8Pow (m + 1))) ≃* ↥(Subgroup.center (DihedralGroup 4))) :
    Group.CentralProduct (le_refl (Subgroup.center (D8Pow (m + 1))))
        (le_refl (Subgroup.center (DihedralGroup 4))) θ ≃* D8Pow (m + 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine (centralProductSymmMulEquiv _ _ θ).trans ?_
  exact centralProductMulEquivOfThetaEq _ _
    (mulEquiv_eq_of_natCard_eq_two
      (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8Pow (Nat.succ_pos m))).2.2.2 _ _)

private noncomputable def d8PowQ8CentralD8MulEquiv (m : ℕ)
    (θ : ↥(Subgroup.center (D8PowQ8 (m + 1))) ≃* ↥(Subgroup.center (DihedralGroup 4))) :
    Group.CentralProduct (le_refl (Subgroup.center (D8PowQ8 (m + 1))))
        (le_refl (Subgroup.center (DihedralGroup 4))) θ ≃* D8PowQ8 (m + 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases m with _ | k
  · refine (centralProductSymmMulEquiv _ _ θ).trans ?_
    exact centralProductMulEquivOfThetaEq _ _
      (mulEquiv_eq_of_natCard_eq_two
        (isExtraspecialPGroup_iff.mp isExtraspecialPGroup_two_quaternionGroup_two).2.2.2 _ _)
  · refine (centralProductSymmMulEquiv _ _ θ).trans ?_
    refine (centralProductAssocOrderTwo (le_refl _) (le_refl _) (le_refl _)
      (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8Pow (Nat.succ_pos k))).2.2.2
      (isExtraspecialPGroup_iff.mp isExtraspecialPGroup_two_quaternionGroup_two).2.2.2
      (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8Pow (Nat.succ_pos (k + 1)))).2.2.2
      (isExtraspecialPGroup_iff.mp
        (isExtraspecialPGroup_d8PowQ8 (Nat.succ_pos (k + 1)))).2.2.2
      _ (d8PowQ8StepTheta k) _ _
      (MulEquiv.refl (D8Pow (k + 2))) (MulEquiv.refl (D8PowQ8 (k + 2)))
      ((Subgroup.map_id _).trans
        (map_inl_center_eq_center_of_natCard_eq (d8PowQ8StepTheta k)
          (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8Pow (Nat.succ_pos k))).2.2.2
          (isExtraspecialPGroup_iff.mp
            (isExtraspecialPGroup_d8PowQ8 (Nat.succ_pos (k + 1)))).2.2.2))).symm

private noncomputable def d8PowCentralQ8MulEquiv (m : ℕ)
    (θ : ↥(Subgroup.center (D8Pow (m + 1))) ≃* ↥(Subgroup.center (QuaternionGroup 2))) :
    Group.CentralProduct (le_refl (Subgroup.center (D8Pow (m + 1))))
        (le_refl (Subgroup.center (QuaternionGroup 2))) θ ≃* D8PowQ8 (m + 2) :=
  centralProductMulEquivOfThetaEq _ _
    (mulEquiv_eq_of_natCard_eq_two
      (isExtraspecialPGroup_iff.mp isExtraspecialPGroup_two_quaternionGroup_two).2.2.2 _ _)

private noncomputable def d8PowQ8CentralQ8MulEquiv (m : ℕ)
    (θ : ↥(Subgroup.center (D8PowQ8 (m + 1))) ≃* ↥(Subgroup.center (QuaternionGroup 2))) :
    Group.CentralProduct (le_refl (Subgroup.center (D8PowQ8 (m + 1))))
        (le_refl (Subgroup.center (QuaternionGroup 2))) θ ≃* D8Pow (m + 2) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rcases m with _ | k
  · refine (centralProductMulEquivOfThetaEq _ _
      (mulEquiv_eq_of_natCard_eq_two
        (isExtraspecialPGroup_iff.mp isExtraspecialPGroup_two_quaternionGroup_two).2.2.2 _
        (MulEquiv.refl _))).trans ?_
    exact q8CentralQ8MulEquivD8CentralD8.trans (d8PowCentralD8MulEquiv 0 _)
  · let Q2CP := Group.CentralProduct
      (le_refl (Subgroup.center (QuaternionGroup 2)))
      (le_refl (Subgroup.center (QuaternionGroup 2)))
      (MulEquiv.refl (↥(Subgroup.center (QuaternionGroup 2))))
    let eQ2D2 : Q2CP ≃* D8Pow 2 :=
      q8CentralQ8MulEquivD8CentralD8.trans (d8PowCentralD8MulEquiv 0 (MulEquiv.refl _))
    have hZ_Q2CP : Nat.card ↥(Subgroup.center Q2CP) = 2 :=
      (natCard_eq_of_equiv (centerRestrictionMulEquiv eQ2D2).toEquiv).trans
        (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8Pow (by omega : 1 ≤ 2))).2.2.2
    refine (centralProductAssocOrderTwo (le_refl _) (le_refl _) (le_refl _)
      (isExtraspecialPGroup_iff.mp isExtraspecialPGroup_two_quaternionGroup_two).2.2.2
      (isExtraspecialPGroup_iff.mp isExtraspecialPGroup_two_quaternionGroup_two).2.2.2
      (isExtraspecialPGroup_iff.mp
        (isExtraspecialPGroup_d8PowQ8 (Nat.succ_pos (k + 1)))).2.2.2
      hZ_Q2CP
      (d8PowQ8StepTheta k) (MulEquiv.refl _) θ
      (centerIsoOfPrimeOrder
        (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8Pow (Nat.succ_pos k))).2.2.2
        hZ_Q2CP)
      (MulEquiv.refl (D8PowQ8 (k + 2))) (MulEquiv.refl Q2CP)
      ((Subgroup.map_id _).trans
        (map_inl_center_eq_center_of_natCard_eq (MulEquiv.refl _)
          (isExtraspecialPGroup_iff.mp isExtraspecialPGroup_two_quaternionGroup_two).2.2.2
          hZ_Q2CP))).trans ?_
    refine (centralProductMulEquivOfMulEquiv
      (le_refl (Subgroup.center (D8Pow (k + 1))))
      (le_refl (Subgroup.center Q2CP))
      (le_refl (Subgroup.center (D8Pow (k + 1))))
      (le_refl (Subgroup.center (D8Pow 2)))
      _
      (MulEquiv.refl (D8Pow (k + 1))) eQ2D2
      (MulEquiv.refl _) (centerRestrictionMulEquiv eQ2D2)
      (fun _ ↦ rfl) (fun _ ↦ rfl)).trans ?_
    have hZ_D8 :=
      (isExtraspecialPGroup_iff.mp isExtraspecialPGroup_two_dihedralGroup_four).2.2.2
    have hZ_Dk1 :=
      (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8Pow (Nat.succ_pos k))).2.2.2
    have hZ_Dk2 :=
      (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8Pow (Nat.succ_pos (k + 1)))).2.2.2
    have hZ_D2 :=
      (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8Pow (by omega : 1 ≤ 2))).2.2.2
    let θ_D2 := centerIsoOfPrimeOrder hZ_D8 hZ_D8
    let θ_Dk1_D8 := centerIsoOfPrimeOrder hZ_Dk1 hZ_D8
    let eL := d8PowCentralD8MulEquiv k θ_Dk1_D8
    have hZ_G12 : Nat.card ↥(Subgroup.center (Group.CentralProduct
        (le_refl (Subgroup.center (D8Pow (k + 1))))
        (le_refl (Subgroup.center (DihedralGroup 4))) θ_Dk1_D8)) = 2 :=
      (natCard_eq_of_equiv (centerRestrictionMulEquiv eL).toEquiv).trans hZ_Dk2
    refine (centralProductAssocOrderTwo (le_refl _) (le_refl _) (le_refl _)
      hZ_D8 hZ_D8 hZ_G12 hZ_D2
      θ_Dk1_D8 θ_D2 (centerIsoOfPrimeOrder hZ_G12 hZ_D8) _
      (MulEquiv.refl _) (MulEquiv.refl _)
      ((Subgroup.map_id _).trans
        (map_inl_center_eq_center_of_natCard_eq θ_D2 hZ_D8 hZ_D2))).symm.trans ?_
    refine (centralProductMulEquivOfMulEquiv (le_refl _) (le_refl _) (le_refl _) (le_refl _)
      _ eL (MulEquiv.refl (DihedralGroup 4))
      (centerRestrictionMulEquiv eL) (MulEquiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl)).trans ?_
    exact d8PowCentralD8MulEquiv (k + 1) _

private noncomputable def centerOfInlMapEq {A C : Type*} [Group A] [Group C]
    (f : A →* C) (hf : Function.Injective f)
    (hmap : (Subgroup.center A).map f = Subgroup.center C) :
    ↥(Subgroup.center A) ≃* ↥(Subgroup.center C) :=
  { toFun := fun a ↦ ⟨f a.1, hmap ▸ ⟨a.1, a.2, rfl⟩⟩
    invFun := fun c ↦
      ⟨Classical.choose (hmap.symm ▸ c.2 : (c : C) ∈ (Subgroup.center A).map f),
        (Classical.choose_spec (hmap.symm ▸ c.2 : (c : C) ∈ (Subgroup.center A).map f)).1⟩
    left_inv := fun a ↦ Subtype.ext (hf
      (Classical.choose_spec (hmap.symm ▸ (⟨f a.1, hmap ▸ ⟨a.1, a.2, rfl⟩⟩ :
        Subgroup.center C).2 : f a.1 ∈ (Subgroup.center A).map f)).2)
    right_inv := fun c ↦ Subtype.ext
      (Classical.choose_spec (hmap.symm ▸ c.2 : (c : C) ∈ (Subgroup.center A).map f)).2
    map_mul' := fun a₁ a₂ ↦ Subtype.ext (map_mul f a₁.1 a₂.1) }

private noncomputable def hePowCentralHeMulEquiv {p : ℕ} [Fact p.Prime] (m : ℕ)
    (θ : ↥(Subgroup.center (HePow p (m + 1))) ≃*
      ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) :
    Group.CentralProduct (le_refl (Subgroup.center (HePow p (m + 1))))
        (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) θ ≃* HePow p (m + 2) :=
  (centralProductSymmMulEquiv _ _ θ).trans
    (heisenbergCentralProductMulEquivOfCenterIso (le_refl _) θ.symm _)

private noncomputable def modPowCentralModMulEquiv {p : ℕ} [Fact p.Prime] (m : ℕ)
    (θ : ↥(Subgroup.center (ModPow p (m + 1))) ≃*
      ↥(Subgroup.center (ModularMaximalCyclicGroup p 0))) :
    Group.CentralProduct (le_refl (Subgroup.center (ModPow p (m + 1))))
        (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) θ ≃* ModPow p (m + 2) := by
  let θ_target := centerIsoOfPrimeOrder
    (isExtraspecialPGroup_iff.mp (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)).2.2.2
    (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_modPow (Nat.succ_pos m))).2.2.2
  let α_Z := θ.symm.trans θ_target.symm
  refine (centralProductSymmMulEquiv _ _ θ).trans ?_
  exact (centralProductMulEquivOfAut (le_refl _) (le_refl _) θ.symm
    (extendCenterAutModularZero p α_Z) α_Z (extendCenterAutModularZero_spec p α_Z)).trans
    (centralProductMulEquivOfThetaEq _ _ (MulEquiv.ext fun z ↦ by
      dsimp only [α_Z, θ_target]; simp; rfl))

private noncomputable def modCentralHeMulEquivModPowTwo {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (θ : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
      ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) :
    Group.CentralProduct (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
        (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) θ ≃* ModPow p 2 := by
  let θ_canon := centerIsoOfPrimeOrder
    (isExtraspecialPGroup_iff.mp (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)).2.2.2
    (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_heisenbergGroup_zmod (p := p))).2.2.2
  refine ((centralProductSymmMulEquiv _ _ θ).trans
    ((heisenbergCentralProductMulEquivOfCenterIso (le_refl _) θ.symm θ_canon.symm).trans
      ((centralProductSymmMulEquiv _ _ θ_canon.symm).trans
        (centralProductMulEquivOfThetaEq _ _ (θ₂ := θ_canon)
          (MulEquiv.ext fun _ ↦ rfl))))).trans ?_
  exact (modCentralModMulEquivModCentralHe hp2).symm.trans
    (modPowCentralModMulEquiv 0 (MulEquiv.refl _))

private noncomputable def subgroupIsoOfMapEq {A C : Type*} [Group A] [Group C]
    {Z : Subgroup A} {W : Subgroup C} (f : A →* C) (hf : Function.Injective f)
    (hmap : Z.map f = W) : Z ≃* W :=
  (Z.equivMapOfInjective f hf).trans (MulEquiv.subgroupCongr hmap)

private noncomputable def modPowCentralHeMulEquiv {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (m : ℕ)
    (θ : ↥(Subgroup.center (ModPow p (m + 1))) ≃*
      ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) :
    Group.CentralProduct (le_refl (Subgroup.center (ModPow p (m + 1))))
        (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) θ ≃* ModPow p (m + 2) := by
  rcases m with _ | k
  · exact modCentralHeMulEquivModPowTwo hp2 θ
  · let θ_M := centerIsoOfPrimeOrder
      (isExtraspecialPGroup_iff.mp (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)).2.2.2
      (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_modPow (Nat.succ_pos k))).2.2.2
    let inlM : ModularMaximalCyclicGroup p 0 →* ModPow p (k + 2) :=
      Group.CentralProduct.inl (G₁ := ModularMaximalCyclicGroup p 0) (G₂ := ModPow p (k + 1))
        (le_refl _) (le_refl _) θ_M
    have hZ_M_inl : (Subgroup.center (ModularMaximalCyclicGroup p 0)).map inlM =
        Subgroup.center (ModPow p (k + 2)) := by
      refine subgroup_eq_of_le_of_natCard_eq ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact inl_mem_center_of_mem_center _ _ θ_M hz
      · exact (natCard_eq_of_equiv
          ((Subgroup.center (ModularMaximalCyclicGroup p 0)).equivMapOfInjective inlM
            (Group.CentralProduct.inl_injective
              (G₁ := ModularMaximalCyclicGroup p 0) (G₂ := ModPow p (k + 1))
              (le_refl _) (le_refl _) θ_M)).symm.toEquiv).trans
          ((isExtraspecialPGroup_iff.mp
            (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)).2.2.2.trans
            (isExtraspecialPGroup_iff.mp
              (isExtraspecialPGroup_modPow (Nat.succ_pos (k + 1)))).2.2.2.symm)
    let eM : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
        ↥(Subgroup.center (ModPow p (k + 2))) :=
      ((Subgroup.center (ModularMaximalCyclicGroup p 0)).equivMapOfInjective inlM
        (Group.CentralProduct.inl_injective
          (G₁ := ModularMaximalCyclicGroup p 0) (G₂ := ModPow p (k + 1))
          (le_refl _) (le_refl _) θ_M)).trans (MulEquiv.subgroupCongr hZ_M_inl)
    let θ_H_to_M : ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) ≃*
        ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) :=
      θ.symm.trans eM.symm
    let eLeft : Group.CentralProduct
        (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
        (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) θ_H_to_M ≃* ModPow p 2 :=
      (centralProductSymmMulEquiv _ _ θ_H_to_M).trans
        (modCentralHeMulEquivModPowTwo hp2 θ_H_to_M.symm)
    let θ_mid := θ_H_to_M.trans
      ((Subgroup.center (ModularMaximalCyclicGroup p 0)).equivMapOfInjective inlM
        (Group.CentralProduct.inl_injective
          (G₁ := ModularMaximalCyclicGroup p 0) (G₂ := ModPow p (k + 1))
          (le_refl _) (le_refl _) θ_M))
    let eBridge : Group.CentralProduct
        (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
        (le_refl (Subgroup.center (ModPow p (k + 2)))) θ.symm ≃*
        Group.CentralProduct
          (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
          hZ_M_inl.le θ_mid :=
      (centralProductMulEquivOfMulEquiv
        (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
        (le_refl (Subgroup.center (ModPow p (k + 2))))
        (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
        hZ_M_inl.le
        θ.symm (MulEquiv.refl _) (MulEquiv.refl _)
        (MulEquiv.refl _) (MulEquiv.subgroupCongr hZ_M_inl.symm)
        (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
        (centralProductMulEquivOfThetaEq _ _ (θ₂ := θ_mid) (MulEquiv.ext fun z ↦ Subtype.ext <| by
          dsimp only [θ_mid, θ_H_to_M, eM]
          simp only [MulEquiv.trans_apply, MulEquiv.symm_trans_apply, MulEquiv.apply_symm_apply]
          rfl))
    let eAssoc := (centralProductAssocMulEquiv
      (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
      (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
      (le_refl (Subgroup.center (ModPow p (k + 1)))) θ_H_to_M θ_M).symm
    let Z_inr := (Subgroup.center (ModularMaximalCyclicGroup p 0)).map
      (Group.CentralProduct.inr
        (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
        (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) θ_H_to_M)
    have hZ_inr_le : Z_inr ≤ Subgroup.center _ := by
      rintro _ ⟨z, hz, rfl⟩; exact inr_mem_center_of_mem_center _ _ θ_H_to_M hz
    have hmap_left : Z_inr.map eLeft.toMonoidHom = Subgroup.center (ModPow p 2) := by
      refine subgroup_eq_of_le_of_natCard_eq ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact (centerRestrictionMulEquiv eLeft ⟨x, hZ_inr_le hx⟩).2
      · have hcard_Zinr : Nat.card Z_inr = p :=
          (natCard_eq_of_equiv
            ((Subgroup.center (ModularMaximalCyclicGroup p 0)).equivMapOfInjective _
              (Group.CentralProduct.inr_injective _ _ θ_H_to_M)).symm.toEquiv).trans
            (isExtraspecialPGroup_iff.mp
              (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)).2.2.2
        exact (natCard_eq_of_equiv
            (Z_inr.equivMapOfInjective eLeft.toMonoidHom eLeft.injective).symm.toEquiv).trans
          (hcard_Zinr.trans
            (isExtraspecialPGroup_iff.mp
              (isExtraspecialPGroup_modPow (by omega : 1 ≤ 2))).2.2.2.symm)
    let eZ₁ := subgroupIsoOfMapEq eLeft.toMonoidHom eLeft.injective hmap_left
    let θ_M2 : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
        ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) :=
      centerIsoOfPrimeOrder
        (isExtraspecialPGroup_iff.mp (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)).2.2.2
        (isExtraspecialPGroup_iff.mp (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)).2.2.2
    let θ_new : ↥(Subgroup.center (ModPow p 2)) ≃* ↥(Subgroup.center (ModPow p (k + 1))) :=
      eZ₁.symm.trans
        ((((Subgroup.center (ModularMaximalCyclicGroup p 0)).equivMapOfInjective
            (Group.CentralProduct.inr
              (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
              (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) θ_H_to_M)
            (Group.CentralProduct.inr_injective _ _ θ_H_to_M)).symm.trans θ_M).trans
          (MulEquiv.refl _))
    let inrM2 : ModularMaximalCyclicGroup p 0 →* ModPow p 2 :=
      Group.CentralProduct.inr
        (G₁ := ModularMaximalCyclicGroup p 0) (G₂ := ModularMaximalCyclicGroup p 0)
        (le_refl _) (le_refl _) θ_M2
    have hZ_M2_inr : (Subgroup.center (ModularMaximalCyclicGroup p 0)).map inrM2 =
        Subgroup.center (ModPow p 2) := by
      refine subgroup_eq_of_le_of_natCard_eq ?_ ?_
      · rintro _ ⟨z, hz, rfl⟩
        exact inr_mem_center_of_mem_center _ _ θ_M2 hz
      · exact (natCard_eq_of_equiv
          ((Subgroup.center (ModularMaximalCyclicGroup p 0)).equivMapOfInjective inrM2
            (Group.CentralProduct.inr_injective
              (G₁ := ModularMaximalCyclicGroup p 0) (G₂ := ModularMaximalCyclicGroup p 0)
              (le_refl _) (le_refl _) θ_M2)).symm.toEquiv).trans
          ((isExtraspecialPGroup_iff.mp
            (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)).2.2.2.trans
            (isExtraspecialPGroup_iff.mp
              (isExtraspecialPGroup_modPow (by omega : 1 ≤ 2))).2.2.2.symm)
    let θ_M2_inner : ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) ≃*
        ↥(Subgroup.center (ModPow p (k + 1))) :=
      (((Subgroup.center (ModularMaximalCyclicGroup p 0)).equivMapOfInjective inrM2
        (Group.CentralProduct.inr_injective
          (G₁ := ModularMaximalCyclicGroup p 0) (G₂ := ModularMaximalCyclicGroup p 0)
          (le_refl _) (le_refl _) θ_M2)).trans (MulEquiv.subgroupCongr hZ_M2_inr)).trans θ_new
    let θ_M2_mid :=
      ((Subgroup.center (ModularMaximalCyclicGroup p 0)).equivMapOfInjective inrM2
        (Group.CentralProduct.inr_injective
          (G₁ := ModularMaximalCyclicGroup p 0) (G₂ := ModularMaximalCyclicGroup p 0)
          (le_refl _) (le_refl _) θ_M2)).symm.trans θ_M2_inner
    let eBridge2 : Group.CentralProduct
        (le_refl (Subgroup.center (ModPow p 2)))
        (le_refl (Subgroup.center (ModPow p (k + 1)))) θ_new ≃*
        Group.CentralProduct hZ_M2_inr.le
          (le_refl (Subgroup.center (ModPow p (k + 1)))) θ_M2_mid :=
      (centralProductMulEquivOfMulEquiv
        (le_refl (Subgroup.center (ModPow p 2)))
        (le_refl (Subgroup.center (ModPow p (k + 1))))
        hZ_M2_inr.le (le_refl (Subgroup.center (ModPow p (k + 1))))
        θ_new (MulEquiv.refl _) (MulEquiv.refl _)
        (MulEquiv.subgroupCongr hZ_M2_inr.symm) (MulEquiv.refl _)
        (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
        (centralProductMulEquivOfThetaEq _ _ (θ₂ := θ_M2_mid) (MulEquiv.ext fun z ↦ by
          simp only [MulEquiv.trans_apply, MulEquiv.refl_apply, θ_M2_mid, θ_M2_inner,
            MulEquiv.apply_symm_apply]
          exact congrArg θ_new (Subtype.ext rfl)))
    let eAssoc2 := centralProductAssocMulEquiv
      (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
      (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
      (le_refl (Subgroup.center (ModPow p (k + 1)))) θ_M2 θ_M2_inner
    let eRight2 : Group.CentralProduct
        (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
        (le_refl (Subgroup.center (ModPow p (k + 1)))) θ_M2_inner ≃*
        ModPow p (k + 2) :=
      (centralProductSymmMulEquiv _ _ θ_M2_inner).trans
        (modPowCentralModMulEquiv (p := p) k θ_M2_inner.symm)
    let Z2_inl := (Subgroup.center (ModularMaximalCyclicGroup p 0)).map
      (Group.CentralProduct.inl
        (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
        (le_refl (Subgroup.center (ModPow p (k + 1)))) θ_M2_inner)
    have hZ2_inl_le : Z2_inl ≤ Subgroup.center _ := by
      rintro _ ⟨z, hz, rfl⟩; exact inl_mem_center_of_mem_center _ _ θ_M2_inner hz
    have hmap_right2 : Z2_inl.map eRight2.toMonoidHom = Subgroup.center (ModPow p (k + 2)) := by
      refine subgroup_eq_of_le_of_natCard_eq ?_ ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact (centerRestrictionMulEquiv eRight2 ⟨x, hZ2_inl_le hx⟩).2
      · have hcard_Z2inl : Nat.card Z2_inl = p :=
          (natCard_eq_of_equiv
            ((Subgroup.center (ModularMaximalCyclicGroup p 0)).equivMapOfInjective _
              (Group.CentralProduct.inl_injective _ _ θ_M2_inner)).symm.toEquiv).trans
            (isExtraspecialPGroup_iff.mp
              (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)).2.2.2
        exact (natCard_eq_of_equiv
            (Z2_inl.equivMapOfInjective eRight2.toMonoidHom eRight2.injective).symm.toEquiv).trans
          (hcard_Z2inl.trans
            (isExtraspecialPGroup_iff.mp
              (isExtraspecialPGroup_modPow (Nat.succ_pos (k + 1)))).2.2.2.symm)
    let eZ₂ := subgroupIsoOfMapEq eRight2.toMonoidHom eRight2.injective hmap_right2
    let θ_final :=
      (MulEquiv.refl (↥(Subgroup.center (ModularMaximalCyclicGroup p 0)))).symm.trans
        ((θ_M2.trans
          ((Subgroup.center (ModularMaximalCyclicGroup p 0)).equivMapOfInjective
            (Group.CentralProduct.inl
              (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
              (le_refl (Subgroup.center (ModPow p (k + 1)))) θ_M2_inner)
            (Group.CentralProduct.inl_injective _ _ θ_M2_inner))).trans eZ₂)
    refine ((centralProductSymmMulEquiv _ _ θ).trans (eBridge.trans eAssoc)).trans ?_
    refine (centralProductMulEquivOfMulEquiv
      hZ_inr_le (le_refl _) (le_refl _) (le_refl _)
      _ eLeft (MulEquiv.refl (ModPow p (k + 1))) eZ₁ (MulEquiv.refl _)
      (fun _ ↦ rfl) (fun _ ↦ rfl)).trans ?_
    refine (eBridge2.trans eAssoc2).trans ?_
    refine (centralProductMulEquivOfMulEquiv
      (le_refl _) hZ2_inl_le (le_refl _) (le_refl _)
      _ (MulEquiv.refl (ModularMaximalCyclicGroup p 0)) eRight2
      (MulEquiv.refl _) eZ₂ (fun _ ↦ rfl) (fun _ ↦ rfl)).trans ?_
    exact (centralProductSymmMulEquiv _ _ θ_final).trans
      (modPowCentralModMulEquiv (p := p) (k + 1) θ_final.symm)

private noncomputable def hePowCentralModMulEquiv {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (m : ℕ)
    (θ : ↥(Subgroup.center (HePow p (m + 1))) ≃*
      ↥(Subgroup.center (ModularMaximalCyclicGroup p 0))) :
    Group.CentralProduct (le_refl (Subgroup.center (HePow p (m + 1))))
        (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) θ ≃* ModPow p (m + 2) := by
  induction m with
  | zero =>
      exact (centralProductSymmMulEquiv _ _ θ).trans (modCentralHeMulEquivModPowTwo hp2 θ.symm)
  | succ k ih =>
      let θ_H := centerIsoOfPrimeOrder
        (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_heisenbergGroup_zmod (p := p))).2.2.2
        (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_hePow (Nat.succ_pos k))).2.2.2
      let inrH : HePow p (k + 1) →* HePow p (k + 2) :=
        Group.CentralProduct.inr (G₁ := TauCeti.HeisenbergGroup (ZMod p)) (G₂ := HePow p (k + 1))
          (le_refl _) (le_refl _) θ_H
      have hZ_H_inr : (Subgroup.center (HePow p (k + 1))).map inrH =
          Subgroup.center (HePow p (k + 2)) := by
        refine subgroup_eq_of_le_of_natCard_eq ?_ ?_
        · rintro _ ⟨z, hz, rfl⟩
          exact inr_mem_center_of_mem_center _ _ θ_H hz
        · exact (natCard_eq_of_equiv
            ((Subgroup.center (HePow p (k + 1))).equivMapOfInjective inrH
              (Group.CentralProduct.inr_injective
                (G₁ := TauCeti.HeisenbergGroup (ZMod p)) (G₂ := HePow p (k + 1))
                (le_refl _) (le_refl _) θ_H)).symm.toEquiv).trans
            ((isExtraspecialPGroup_iff.mp
              (isExtraspecialPGroup_hePow (Nat.succ_pos k))).2.2.2.trans
              (isExtraspecialPGroup_iff.mp
                (isExtraspecialPGroup_hePow (Nat.succ_pos (k + 1)))).2.2.2.symm)
      let eInrH : ↥(Subgroup.center (HePow p (k + 1))) ≃*
          ↥(Subgroup.center (HePow p (k + 2))) :=
        ((Subgroup.center (HePow p (k + 1))).equivMapOfInjective inrH
          (Group.CentralProduct.inr_injective
            (G₁ := TauCeti.HeisenbergGroup (ZMod p)) (G₂ := HePow p (k + 1))
            (le_refl _) (le_refl _) θ_H)).trans (MulEquiv.subgroupCongr hZ_H_inr)
      let θ_inner : ↥(Subgroup.center (HePow p (k + 1))) ≃*
          ↥(Subgroup.center (ModularMaximalCyclicGroup p 0)) :=
        eInrH.trans θ
      let θ_mid :=
        ((Subgroup.center (HePow p (k + 1))).equivMapOfInjective inrH
          (Group.CentralProduct.inr_injective
            (G₁ := TauCeti.HeisenbergGroup (ZMod p)) (G₂ := HePow p (k + 1))
            (le_refl _) (le_refl _) θ_H)).symm.trans θ_inner
      let eBridge : Group.CentralProduct
          (le_refl (Subgroup.center (HePow p (k + 2))))
          (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) θ ≃*
          Group.CentralProduct hZ_H_inr.le
            (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) θ_mid :=
        (centralProductMulEquivOfMulEquiv
          (le_refl (Subgroup.center (HePow p (k + 2))))
          (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
          hZ_H_inr.le (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
          θ (MulEquiv.refl _) (MulEquiv.refl _)
          (MulEquiv.subgroupCongr hZ_H_inr.symm) (MulEquiv.refl _)
          (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
          (centralProductMulEquivOfThetaEq _ _ (θ₂ := θ_mid) (MulEquiv.ext fun z ↦ by
            simp only [MulEquiv.trans_apply, MulEquiv.refl_apply, θ_mid, θ_inner, eInrH,
              MulEquiv.apply_symm_apply]
            exact congrArg θ (Subtype.ext rfl)))
      let eAssoc := centralProductAssocMulEquiv
        (le_refl (Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
        (le_refl (Subgroup.center (HePow p (k + 1))))
        (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) θ_H θ_inner
      let eRight : Group.CentralProduct
          (le_refl (Subgroup.center (HePow p (k + 1))))
          (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) θ_inner ≃*
          ModPow p (k + 2) :=
        ih θ_inner
      let Z_inl := (Subgroup.center (HePow p (k + 1))).map
        (Group.CentralProduct.inl
          (le_refl (Subgroup.center (HePow p (k + 1))))
          (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) θ_inner)
      have hZ_inl_le : Z_inl ≤ Subgroup.center _ := by
        rintro _ ⟨z, hz, rfl⟩; exact inl_mem_center_of_mem_center _ _ θ_inner hz
      have hmap_right : Z_inl.map eRight.toMonoidHom = Subgroup.center (ModPow p (k + 2)) := by
        refine subgroup_eq_of_le_of_natCard_eq ?_ ?_
        · rintro _ ⟨x, hx, rfl⟩
          exact (centerRestrictionMulEquiv eRight ⟨x, hZ_inl_le hx⟩).2
        · have hcard_Zinl : Nat.card Z_inl = p :=
            (natCard_eq_of_equiv
              ((Subgroup.center (HePow p (k + 1))).equivMapOfInjective _
                (Group.CentralProduct.inl_injective _ _ θ_inner)).symm.toEquiv).trans
              (isExtraspecialPGroup_iff.mp
                (isExtraspecialPGroup_hePow (Nat.succ_pos k))).2.2.2
          exact (natCard_eq_of_equiv
              (Z_inl.equivMapOfInjective eRight.toMonoidHom eRight.injective).symm.toEquiv).trans
            (hcard_Zinl.trans
              (isExtraspecialPGroup_iff.mp
                (isExtraspecialPGroup_modPow (Nat.succ_pos (k + 1)))).2.2.2.symm)
      let eZ₂ := subgroupIsoOfMapEq eRight.toMonoidHom eRight.injective hmap_right
      let θ_post :=
        (MulEquiv.refl (↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))).symm.trans
          ((θ_H.trans
            ((Subgroup.center (HePow p (k + 1))).equivMapOfInjective
              (Group.CentralProduct.inl
                (le_refl (Subgroup.center (HePow p (k + 1))))
                (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0))) θ_inner)
              (Group.CentralProduct.inl_injective _ _ θ_inner))).trans eZ₂)
      refine (eBridge.trans eAssoc).trans ?_
      refine (centralProductMulEquivOfMulEquiv
        (le_refl _) hZ_inl_le (le_refl _) (le_refl _)
        _ (MulEquiv.refl (TauCeti.HeisenbergGroup (ZMod p))) eRight
        (MulEquiv.refl _) eZ₂ (fun _ ↦ rfl) (fun _ ↦ rfl)).trans ?_
      exact (centralProductSymmMulEquiv _ _ θ_post).trans
        (modPowCentralHeMulEquiv hp2 (k + 1) θ_post.symm)

end InductiveCombining

/-! ### 4. Classification Theorem (`Lemma 2.1(i)`) -/

section Lemma2_1_i

/-- `Lemma 2.1(i)` for $p = 2$: every finite extraspecial $2$-group $G$ has order $2^{2n+1}$
for some $n \ge 1$, and $G \simeq_* D_8^{\circ n}$ or $G \simeq_* D_8^{\circ (n-1)} \circ Q_8$. -/
theorem lemma_2_1_i_two {G : Type*} [Group G] [Finite G] (hG : IsExtraspecialPGroup 2 G) :
    ∃ n ≥ 1, Nat.card G = 2 ^ (2 * n + 1) ∧
      (Nonempty (G ≃* D8Pow n) ∨ Nonempty (G ≃* D8PowQ8 n)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨n, hn, _, _, hcard⟩ := hG.exists_rank_and_natCard
  refine ⟨n, hn, hcard, ?_⟩
  suffices hall : ∀ m ≥ 1, ∀ (H : Type _) [Group H] [Finite H],
      IsExtraspecialPGroup 2 H → Nat.card H = 2 ^ (2 * m + 1) →
      Nonempty (H ≃* D8Pow m) ∨ Nonempty (H ≃* D8PowQ8 m) from
    hall n hn G hG hcard
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro H _ _ hH hHcard
    exact nonempty_mulEquiv_dihedralFour_or_quaternionTwo hH (by simpa using hHcard)
  | succ m hm ih =>
    intro H _ _ hH hHcard
    obtain ⟨A, K, θ, hA, hAcard, hK, hKcard, ⟨eAK⟩⟩ :=
      exists_centralProduct_split_of_isExtraspecialPGroup hH hm hHcard
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show 1 + r + 1 = r + 2 by omega]
    rcases nonempty_mulEquiv_dihedralFour_or_quaternionTwo hA hAcard with ⟨⟨eA⟩⟩ | ⟨⟨eA⟩⟩
    · rcases ih K hK hKcard with ⟨⟨eK⟩⟩ | ⟨⟨eK⟩⟩
      · rw [Nat.add_comm 1 r] at eK
        refine Or.inl ⟨eAK.trans ((centralProductSymmMulEquiv _ _ θ).trans ?_)⟩
        exact (centralProductMulEquivOfMulEquiv _ _ _ _ _ eK eA
          (centerRestrictionMulEquiv eK) (centerRestrictionMulEquiv eA)
          (fun _ ↦ rfl) (fun _ ↦ rfl)).trans (d8PowCentralD8MulEquiv r _)
      · rw [Nat.add_comm 1 r] at eK
        refine Or.inr ⟨eAK.trans ((centralProductSymmMulEquiv _ _ θ).trans ?_)⟩
        exact (centralProductMulEquivOfMulEquiv _ _ _ _ _ eK eA
          (centerRestrictionMulEquiv eK) (centerRestrictionMulEquiv eA)
          (fun _ ↦ rfl) (fun _ ↦ rfl)).trans (d8PowQ8CentralD8MulEquiv r _)
    · rcases ih K hK hKcard with ⟨⟨eK⟩⟩ | ⟨⟨eK⟩⟩
      · rw [Nat.add_comm 1 r] at eK
        refine Or.inr ⟨eAK.trans ((centralProductSymmMulEquiv _ _ θ).trans ?_)⟩
        exact (centralProductMulEquivOfMulEquiv _ _ _ _ _ eK eA
          (centerRestrictionMulEquiv eK) (centerRestrictionMulEquiv eA)
          (fun _ ↦ rfl) (fun _ ↦ rfl)).trans (d8PowCentralQ8MulEquiv r _)
      · rw [Nat.add_comm 1 r] at eK
        refine Or.inl ⟨eAK.trans ((centralProductSymmMulEquiv _ _ θ).trans ?_)⟩
        exact (centralProductMulEquivOfMulEquiv _ _ _ _ _ eK eA
          (centerRestrictionMulEquiv eK) (centerRestrictionMulEquiv eA)
          (fun _ ↦ rfl) (fun _ ↦ rfl)).trans (d8PowQ8CentralQ8MulEquiv r _)

/-- `Lemma 2.1(i)` for odd primes $p \ge 3$: every finite extraspecial $p$-group $G$ has order
$p^{2n+1}$ for some $n \ge 1$, and $G \simeq_* He_p^{\circ n}$ or $G \simeq_* M_{p^3}^{\circ n}$. -/
theorem lemma_2_1_i_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G : Type*} [Group G] [Finite G]
    (hG : IsExtraspecialPGroup p G) :
    ∃ n ≥ 1, Nat.card G = p ^ (2 * n + 1) ∧
      (Nonempty (G ≃* HePow p n) ∨ Nonempty (G ≃* ModPow p n)) := by
  obtain ⟨n, hn, _, _, hcard⟩ := hG.exists_rank_and_natCard
  refine ⟨n, hn, hcard, ?_⟩
  suffices hall : ∀ m ≥ 1, ∀ (H : Type _) [Group H] [Finite H],
      IsExtraspecialPGroup p H → Nat.card H = p ^ (2 * m + 1) →
      Nonempty (H ≃* HePow p m) ∨ Nonempty (H ≃* ModPow p m) from
    hall n hn G hG hcard
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    intro H _ _ hH hHcard
    exact nonempty_mulEquiv_heisenberg_or_modular_of_card_eq_prime_cube hp2
      (by simpa using hHcard) hH.not_isMulCommutative
  | succ m hm ih =>
    intro H _ _ hH hHcard
    obtain ⟨A, K, θ, hA, hAcard, hK, hKcard, ⟨eAK⟩⟩ :=
      exists_centralProduct_split_of_isExtraspecialPGroup hH hm hHcard
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hm
    rw [show 1 + r + 1 = r + 2 by omega]
    rcases nonempty_mulEquiv_heisenberg_or_modular_of_card_eq_prime_cube hp2
      hAcard hA.not_isMulCommutative with ⟨⟨eA⟩⟩ | ⟨⟨eA⟩⟩
    · rcases ih K hK hKcard with ⟨⟨eK⟩⟩ | ⟨⟨eK⟩⟩
      · rw [Nat.add_comm 1 r] at eK
        refine Or.inl ⟨eAK.trans ((centralProductSymmMulEquiv _ _ θ).trans ?_)⟩
        exact (centralProductMulEquivOfMulEquiv _ _ _ _ _ eK eA
          (centerRestrictionMulEquiv eK) (centerRestrictionMulEquiv eA)
          (fun _ ↦ rfl) (fun _ ↦ rfl)).trans (hePowCentralHeMulEquiv r _)
      · rw [Nat.add_comm 1 r] at eK
        refine Or.inr ⟨eAK.trans ((centralProductSymmMulEquiv _ _ θ).trans ?_)⟩
        exact (centralProductMulEquivOfMulEquiv _ _ _ _ _ eK eA
          (centerRestrictionMulEquiv eK) (centerRestrictionMulEquiv eA)
          (fun _ ↦ rfl) (fun _ ↦ rfl)).trans (modPowCentralHeMulEquiv hp2 r _)
    · rcases ih K hK hKcard with ⟨⟨eK⟩⟩ | ⟨⟨eK⟩⟩
      · rw [Nat.add_comm 1 r] at eK
        refine Or.inr ⟨eAK.trans ((centralProductSymmMulEquiv _ _ θ).trans ?_)⟩
        exact (centralProductMulEquivOfMulEquiv _ _ _ _ _ eK eA
          (centerRestrictionMulEquiv eK) (centerRestrictionMulEquiv eA)
          (fun _ ↦ rfl) (fun _ ↦ rfl)).trans (hePowCentralModMulEquiv hp2 r _)
      · rw [Nat.add_comm 1 r] at eK
        refine Or.inr ⟨eAK.trans ((centralProductSymmMulEquiv _ _ θ).trans ?_)⟩
        exact (centralProductMulEquivOfMulEquiv _ _ _ _ _ eK eA
          (centerRestrictionMulEquiv eK) (centerRestrictionMulEquiv eA)
          (fun _ ↦ rfl) (fun _ ↦ rfl)).trans (modPowCentralModMulEquiv r _)

/-- **`Lemma 2.1(i)`** (`main.tex` lines 112–114): every finite extraspecial $p$-group $G$ has
order $p^{2n+1}$ for some integer $n \ge 1$, and
* if $p = 2$, $G \simeq_* D_8^{\circ n}$ or $G \simeq_* D_8^{\circ (n-1)} \circ Q_8$;
* if $p \neq 2$, $G \simeq_* He_p^{\circ n}$ or $G \simeq_* M_{p^3}^{\circ n}$. -/
theorem lemma_2_1_i {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsExtraspecialPGroup p G) :
    ∃ n ≥ 1, Nat.card G = p ^ (2 * n + 1) ∧
      (if p = 2 then Nonempty (G ≃* D8Pow n) ∨ Nonempty (G ≃* D8PowQ8 n)
       else Nonempty (G ≃* HePow p n) ∨ Nonempty (G ≃* ModPow p n)) := by
  by_cases hp2 : p = 2
  · subst hp2
    simpa using lemma_2_1_i_two hG
  · simpa [hp2] using lemma_2_1_i_odd hp2 hG

end Lemma2_1_i

end Papers.arxiv_2405_04141

end
