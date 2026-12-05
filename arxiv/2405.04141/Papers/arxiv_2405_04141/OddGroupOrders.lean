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

public import Papers.arxiv_2405_04141.Defs
public import Papers.arxiv_2405_04141.ModularFactorExchange
public import Papers.arxiv_2405_04141.OddIteratedFactorExchange

import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Element Orders in Odd-Prime Extraspecial, Almost Extraspecial, and Generalized Extraspecial Groups

This module formalizes the odd-prime results of Section 2 (regularity and powerfulness remarks at
`main.tex` line 214, and `Theorem 2.7` (i)–(vi) at `main.tex` lines 218–226) of Mihai-Silviu
Lazorec, *Element orders in extraspecial groups* (`arXiv:2405.04141`,
`main.tex`).

## Main declarations

* `IsGeneralizedExtraspecialPGroup.isRegularPGroup_of_odd`,
  `IsGeneralizedExtraspecialPGroup.commutator_eq_agemoSubgroup_one_of_odd`,
  `IsGeneralizedExtraspecialPGroup.isPowerfulPGroup_of_odd_of_exponent_eq_sq`: regularity of all
  odd-prime generalized extraspecial $p$-groups and powerfulness when $\exp(G) = p^2$.
* `isGeneralizedExtraspecialPGroup_hePowCp2`, `isGeneralizedExtraspecialPGroup_prod_elemAbelian`:
  generalized extraspecial structure of $He_p^{\circ n} \circ C_{p^2}$ and direct products with
  elementary abelian $p$-groups $C_p^k$.
* `exponent_hePow`, `exponent_modPow`, `exponent_hePowCp2`,
  `exponent_prod_elemAbelian_of_exponent_eq_prime`,
  `exponent_prod_elemAbelian_of_exponent_eq_prime_sq`: exponents of the six canonical odd-prime
  families.
* `theorem_2_7_i`, `theorem_2_7_ii`, `theorem_2_7_iii`, `theorem_2_7_iv`, `theorem_2_7_v`,
  `theorem_2_7_vi`: exact formulas for $n_p(G)$, $n_{p^2}(G)$, and $\psi(G)$ across all six
  families of odd-prime (generalized/almost) extraspecial $p$-groups.
-/

public section

namespace Papers.arxiv_2405_04141

open Subgroup
open scoped commutatorElement

/-! ### 1. Regularity and Powerfulness of Odd Generalized Extraspecial $p$-Groups -/

section RegularAndPowerful

/-- Every odd-prime generalized extraspecial $p$-group is regular (`main.tex` line 214). -/
theorem IsGeneralizedExtraspecialPGroup.isRegularPGroup_of_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    {G : Type*} [Group G] (hG : IsGeneralizedExtraspecialPGroup p G) :
    IsRegularPGroup p G := by
  obtain ⟨_, hP, _, _, hZ⟩ := hG
  exact hP.isRegularPGroup_of_commutator_le_center hp2 hZ

/-- For an odd-prime generalized extraspecial $p$-group $G$ of exponent $p^2$,
$G' = \mho^1(G)$ (`main.tex` line 214). -/
theorem IsGeneralizedExtraspecialPGroup.commutator_eq_agemoSubgroup_one_of_odd {p : ℕ}
    [Fact p.Prime] (_hp2 : p ≠ 2) {G : Type*} [Group G]
    (hG : IsGeneralizedExtraspecialPGroup p G) (hexp : Monoid.exponent G = p ^ 2) :
    commutator G = agemoSubgroup p 1 G := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, hP, hΦ, hcard, _⟩ := hG
  have hex : ∃ g : G, g ^ p ≠ 1 := by
    by_contra hall
    push Not at hall
    have hle := Nat.le_of_dvd hp.pos (hexp ▸ Monoid.exponent_dvd_of_forall_pow_eq_one hall)
    nlinarith [hp.two_le]
  rw [agemoSubgroup_def]
  exact hP.commutator_eq_top_agemo_one_of_frattini_eq_commutator hΦ.symm hcard hex

/-- Every odd-prime generalized extraspecial $p$-group of exponent $p^2$ is powerful
(`main.tex` line 214). -/
theorem IsGeneralizedExtraspecialPGroup.isPowerfulPGroup_of_odd_of_exponent_eq_sq {p : ℕ}
    [Fact p.Prime] (hp2 : p ≠ 2) {G : Type*} [Group G]
    (hG : IsGeneralizedExtraspecialPGroup p G) (hexp : Monoid.exponent G = p ^ 2) :
    IsPowerfulPGroup p G := by
  have hp : p.Prime := Fact.out
  obtain ⟨_, hP, hΦ, hcard, _⟩ := hG
  have hex : ∃ g : G, g ^ p ≠ 1 := by
    by_contra hall
    push Not at hall
    have hle := Nat.le_of_dvd hp.pos (hexp ▸ Monoid.exponent_dvd_of_forall_pow_eq_one hall)
    nlinarith [hp.two_le]
  exact hP.isPowerfulPGroup_of_frattini_eq_commutator_of_odd hp2 hΦ.symm hcard hex

end RegularAndPowerful

/-! ### 2. Generalized Extraspecial Structure and Exponents for Odd-Prime Families -/

section OddFamilyStructure

private lemma commutatorElement_inl_mul_inr {G₁ G₂ : Type*} [Group G₁] [CommGroup G₂]
    {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}
    (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂) (θ : Z₁ ≃* Z₂)
    (a₁ b₁ : G₁) (a₂ b₂ : G₂) :
    ⁅Group.CentralProduct.inl hZ₁ hZ₂ θ a₁ * Group.CentralProduct.inr hZ₁ hZ₂ θ a₂,
      Group.CentralProduct.inl hZ₁ hZ₂ θ b₁ * Group.CentralProduct.inr hZ₁ hZ₂ θ b₂⁆ =
      Group.CentralProduct.inl hZ₁ hZ₂ θ ⁅a₁, b₁⁆ := by
  let inl := Group.CentralProduct.inl hZ₁ hZ₂ θ
  let inr := Group.CentralProduct.inr hZ₁ hZ₂ θ
  have hcomm := Group.CentralProduct.commute_inl_inr hZ₁ hZ₂ θ
  have c1 : Commute (inr a₂) (inl b₁) := (hcomm b₁ a₂).symm
  have c2 : Commute (inr b₂) (inl a₁⁻¹) := (hcomm a₁⁻¹ b₂).symm
  rw [commutatorElement_def, commutatorElement_def, mul_inv_rev, mul_inv_rev,
    ← map_inv, ← map_inv, ← map_inv, ← map_inv, map_mul, map_mul, map_mul]
  calc (inl a₁ * inr a₂) * (inl b₁ * inr b₂) * (inr a₂⁻¹ * inl a₁⁻¹) *
        (inr b₂⁻¹ * inl b₁⁻¹)
      = inl a₁ * ((inr a₂ * inl b₁) * inr b₂) * (inr a₂⁻¹ * inl a₁⁻¹) *
          (inr b₂⁻¹ * inl b₁⁻¹) := by simp only [mul_assoc]
    _ = inl a₁ * ((inl b₁ * inr a₂) * inr b₂) * (inr a₂⁻¹ * inl a₁⁻¹) *
          (inr b₂⁻¹ * inl b₁⁻¹) := by rw [c1.eq]
    _ = inl a₁ * inl b₁ * (inr a₂ * (inr b₂ * inr a₂⁻¹)) * inl a₁⁻¹ *
          (inr b₂⁻¹ * inl b₁⁻¹) := by simp only [mul_assoc]
    _ = inl a₁ * inl b₁ * inr b₂ * inl a₁⁻¹ * (inr b₂⁻¹ * inl b₁⁻¹) := by
          have ha2 : inr a₂ * (inr b₂ * inr a₂⁻¹) = inr b₂ := by
            rw [← map_mul, ← map_mul, mul_comm a₂, mul_assoc, inv_mul_cancel, mul_one]
          rw [ha2]
    _ = inl a₁ * inl b₁ * ((inr b₂ * inl a₁⁻¹) * inr b₂⁻¹) * inl b₁⁻¹ := by
          simp only [mul_assoc]
    _ = inl a₁ * inl b₁ * ((inl a₁⁻¹ * inr b₂) * inr b₂⁻¹) * inl b₁⁻¹ := by rw [c2.eq]
    _ = inl a₁ * inl b₁ * inl a₁⁻¹ * inl b₁⁻¹ := by
          simp only [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

private theorem isGeneralizedExtraspecialPGroup_hePow_central_cp2 (p m : ℕ) [Fact p.Prime] :
    IsGeneralizedExtraspecialPGroup p
      (Group.CentralProduct (le_refl (Subgroup.center (HePow p (m + 1))))
        (show Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))) ≤
            Subgroup.center (Multiplicative (ZMod (p ^ 2))) by
          rw [Subgroup.center_eq_top]; exact le_top)
        (centerIsoCyclicPrimeSq (isExtraspecialPGroup_hePow (p := p) (Nat.succ_pos m)))) := by
  have hp : p.Prime := Fact.out
  have hZ_p2 : Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))) ≤
      Subgroup.center (Multiplicative (ZMod (p ^ 2))) := by
    rw [Subgroup.center_eq_top]; exact le_top
  have hHe := isExtraspecialPGroup_hePow (p := p) (Nat.succ_pos m)
  obtain ⟨hP_He, hΦ_He, hZ_He, hcard_He⟩ := isExtraspecialPGroup_iff.mp hHe
  let θ := centerIsoCyclicPrimeSq hHe
  let G := Group.CentralProduct (le_refl (Subgroup.center (HePow p (m + 1)))) hZ_p2 θ
  let inl := Group.CentralProduct.inl (le_refl (Subgroup.center (HePow p (m + 1)))) hZ_p2 θ
  let inr := Group.CentralProduct.inr (le_refl (Subgroup.center (HePow p (m + 1)))) hZ_p2 θ
  have hinj := Group.CentralProduct.inl_injective
    (le_refl (Subgroup.center (HePow p (m + 1)))) hZ_p2 θ
  have hP : IsPGroup p G :=
    IsPGroup.of_card (natCard_hePowCp2 (p := p) (Nat.succ_pos m))
  have hcomm_le : commutator G ≤ (Subgroup.center (HePow p (m + 1))).map inl := by
    rw [_root_.commutator_def, Subgroup.commutator_le]
    intro a _ b _
    obtain ⟨⟨a₁, a₂⟩, rfl⟩ := Group.CentralProduct.mkHom_surjective _ hZ_p2 θ a
    obtain ⟨⟨b₁, b₂⟩, rfl⟩ := Group.CentralProduct.mkHom_surjective _ hZ_p2 θ b
    rw [mkHom_eq_inl_mul_inr, mkHom_eq_inl_mul_inr, commutatorElement_inl_mul_inr]
    refine ⟨⁅a₁, b₁⁆, hZ_He.le (_root_.commutator_def (HePow p (m + 1)) ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a₁) (Subgroup.mem_top b₁)), rfl⟩
  have hle_map : (Subgroup.center (HePow p (m + 1))).map inl ≤ commutator G := by
    have hmap_le : (commutator (HePow p (m + 1))).map inl ≤ commutator G := by
      rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    exact (Subgroup.map_mono (le_of_eq hZ_He.symm)).trans hmap_le
  have hcomm_eq : commutator G = (Subgroup.center (HePow p (m + 1))).map inl :=
    le_antisymm hcomm_le hle_map
  have hcard_c : Nat.card ↥(commutator G) = p := by
    rw [hcomm_eq]
    exact (natCard_eq_of_equiv
      ((Subgroup.center (HePow p (m + 1))).equivMapOfInjective inl hinj).toEquiv).symm.trans
      hcard_He
  have hZ_le : commutator G ≤ Subgroup.center G := by
    rw [hcomm_eq]
    rintro _ ⟨z, hz, rfl⟩
    exact inl_mem_center_of_mem_center _ hZ_p2 θ hz
  have hΦ : commutator G = frattini G := by
    refine le_antisymm (hP.commutator_le_frattini) ?_
    rw [hP.frattini_eq_top_agemo_sup_commutator]
    refine sup_le ?_ le_rfl
    rw [Subgroup.agemo_le_iff]
    intro q _
    obtain ⟨⟨a, c⟩, rfl⟩ := Group.CentralProduct.mkHom_surjective _ hZ_p2 θ q
    rw [mkHom_eq_inl_mul_inr,
      (Group.CentralProduct.commute_inl_inr _ hZ_p2 θ a c).mul_pow (p ^ 1),
      ← map_pow, ← map_pow, hcomm_eq]
    simp only [pow_one]
    have ha_mem : a ^ p ∈ Subgroup.center (HePow p (m + 1)) :=
      hP_He.pow_prime_mem_center hΦ_He hZ_He a
    have hc_mem : c ^ p ∈ Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))) := by
      rw [Subgroup.mem_zpowers_iff]
      refine ⟨((Multiplicative.toAdd c).val : ℤ), Multiplicative.toAdd.injective ?_⟩
      change Multiplicative.toAdd
        (Multiplicative.ofAdd (p : ZMod (p ^ 2)) ^ ((Multiplicative.toAdd c).val : ℤ)) = _
      rw [← ofAdd_zsmul]
      simp [toAdd_pow, zsmul_eq_mul, nsmul_eq_mul, mul_comm]
    have hinr_eq : inr (c ^ p) = inl (θ.symm ⟨c ^ p, hc_mem⟩ : HePow p (m + 1)) := by
      have h1 := Group.CentralProduct.inl_coe_eq_inr_theta
        (le_refl (Subgroup.center (HePow p (m + 1)))) hZ_p2 θ (θ.symm ⟨c ^ p, hc_mem⟩)
      simpa only [MulEquiv.apply_symm_apply] using h1.symm
    rw [hinr_eq, ← map_mul]
    exact ⟨a ^ p * (θ.symm ⟨c ^ p, hc_mem⟩ : HePow p (m + 1)),
      Subgroup.mul_mem _ ha_mem (θ.symm ⟨c ^ p, hc_mem⟩).2, rfl⟩
  exact ⟨inferInstance, hP, hΦ, hcard_c, hZ_le⟩

/-- For every prime $p$ and $n \ge 1$, `HePowCp2 p n` ($He_p^{\circ n} \circ C_{p^2}$) is a
generalized extraspecial $p$-group. -/
theorem isGeneralizedExtraspecialPGroup_hePowCp2 {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) :
    IsGeneralizedExtraspecialPGroup p (HePowCp2 p n) := by
  rcases n with _ | m
  · omega
  · exact isGeneralizedExtraspecialPGroup_hePow_central_cp2 p m

private lemma exponent_eq_prime_sq_of_dvd_of_exists_pow_ne_one {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hdvd : Monoid.exponent G ∣ p ^ 2)
    {g : G} (hg : g ^ p ≠ 1) :
    Monoid.exponent G = p ^ 2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨k, hk_le, hk_eq⟩ := (Nat.dvd_prime_pow hp).mp hdvd
  interval_cases k
  · exfalso
    have h1 : Monoid.exponent G = 1 := by simpa using hk_eq
    apply hg
    rw [← pow_one g, ← h1, Monoid.pow_exponent_eq_one, one_pow]
  · exfalso
    have hp1 : Monoid.exponent G = p := by simpa using hk_eq
    apply hg
    rw [← hp1, Monoid.pow_exponent_eq_one]
  · exact hk_eq

/-- For an odd prime $p$ and $n \ge 1$, `HePow p n` ($He_p^{\circ n}$) has exponent $p$. -/
theorem exponent_hePow {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    Monoid.exponent (HePow p n) = p := by
  have hp : p.Prime := Fact.out
  have hp_gt : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  have hpow : ∀ x : HePow p n, x ^ p = 1 := by
    intro x
    let e := hePowMulEquivExtraspecialPlus (p := p) hn
    apply e.injective
    rw [map_pow, map_one]
    exact ExtraspecialPlus.pow_prime_eq_one_of_odd hp hp_gt (e x)
  exact (hp.eq_one_or_self_of_dvd _ (Monoid.exponent_dvd_of_forall_pow_eq_one hpow)).resolve_left
    fun h1 ↦ (isExtraspecialPGroup_hePow hn).not_isMulCommutative ⟨⟨fun a b ↦ by
      rw [show a = 1 by rw [← pow_one a, ← h1, Monoid.pow_exponent_eq_one],
        show b = 1 by rw [← pow_one b, ← h1, Monoid.pow_exponent_eq_one]]⟩⟩

/-- For an odd prime $p$ and $n \ge 1$, `ModPow p n` ($M_{p^3}^{\circ n}$) has exponent $p^2$. -/
theorem exponent_modPow {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) :
    Monoid.exponent (ModPow p n) = p ^ 2 := by
  have hdvd : Monoid.exponent (ModPow p n) ∣ p ^ 2 :=
    (IsExtraspecialPGroup.isGeneralizedExtraspecialPGroup
      (isExtraspecialPGroup_modPow (p := p) hn)).exponent_dvd_sq
  rcases n with _ | m
  · omega
  · rcases m with _ | k
    · exact exponent_eq_prime_sq_of_dvd_of_exists_pow_ne_one hdvd
        (g := ModularMaximalCyclicGroup.genU p) ModularMaximalCyclicGroup.genU_pow_prime_ne_one
    · let θ := centerIsoOfPrimeOrder
        (isExtraspecialPGroup_iff.mp
          (ModularMaximalCyclicGroup.isExtraspecialPGroup_zero p)).2.2.2
        (isExtraspecialPGroup_iff.mp
          (isExtraspecialPGroup_modPow (p := p) (by omega : 1 ≤ k + 1))).2.2.2
      let inl := Group.CentralProduct.inl
        (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
        (le_refl (Subgroup.center (ModPow p (k + 1)))) θ
      have hinj := Group.CentralProduct.inl_injective
        (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
        (le_refl (Subgroup.center (ModPow p (k + 1)))) θ
      refine exponent_eq_prime_sq_of_dvd_of_exists_pow_ne_one hdvd
        (g := inl (ModularMaximalCyclicGroup.genU p)) fun h1 ↦ ?_
      change (Group.CentralProduct.inl
          (le_refl (Subgroup.center (ModularMaximalCyclicGroup p 0)))
          (le_refl (Subgroup.center (ModPow p (k + 1)))) θ
          (ModularMaximalCyclicGroup.genU p)) ^ p = 1 at h1
      rw [← map_pow] at h1
      exact ModularMaximalCyclicGroup.genU_pow_prime_ne_one (hinj (h1.trans (map_one inl).symm))

/-- For any prime $p$ and $n \ge 1$, `HePowCp2 p n` ($He_p^{\circ n} \circ C_{p^2}$) has
exponent $p^2$. -/
theorem exponent_hePowCp2 {p n : ℕ} [Fact p.Prime] (hn : 1 ≤ n) :
    Monoid.exponent (HePowCp2 p n) = p ^ 2 := by
  have hp : p.Prime := Fact.out
  have hdvd : Monoid.exponent (HePowCp2 p n) ∣ p ^ 2 :=
    (isGeneralizedExtraspecialPGroup_hePowCp2 (p := p) hn).exponent_dvd_sq
  rcases n with _ | m
  · omega
  · have hZ_p2 : Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))) ≤
        Subgroup.center (Multiplicative (ZMod (p ^ 2))) := by
      rw [Subgroup.center_eq_top]; exact le_top
    let θ := centerIsoCyclicPrimeSq (isExtraspecialPGroup_hePow (p := p) (Nat.succ_pos m))
    let inr := Group.CentralProduct.inr (le_refl (Subgroup.center (HePow p (m + 1)))) hZ_p2 θ
    have hinj := Group.CentralProduct.inr_injective
      (le_refl (Subgroup.center (HePow p (m + 1)))) hZ_p2 θ
    refine exponent_eq_prime_sq_of_dvd_of_exists_pow_ne_one hdvd
      (g := inr (Multiplicative.ofAdd (1 : ZMod (p ^ 2)))) fun h1 ↦ ?_
    change (Group.CentralProduct.inr
        (le_refl (Subgroup.center (HePow p (m + 1)))) hZ_p2 θ
        (Multiplicative.ofAdd (1 : ZMod (p ^ 2)))) ^ p = 1 at h1
    rw [← map_pow] at h1
    have h0 := Multiplicative.toAdd.injective (hinj (h1.trans (map_one inr).symm))
    simp only [toAdd_ofAdd, nsmul_eq_mul, mul_one] at h0
    have hdvd_sq : p ^ 2 ∣ p := (ZMod.natCast_eq_zero_iff p (p ^ 2)).mp h0
    have hle := Nat.le_of_dvd hp.pos hdvd_sq
    nlinarith [hp.two_le]

/-- Taking a direct product with $C_p^k$ preserves `IsGeneralizedExtraspecialPGroup p`. -/
theorem IsGeneralizedExtraspecialPGroup.prod_elemAbelian {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hG : IsGeneralizedExtraspecialPGroup p G) (k : ℕ) :
    IsGeneralizedExtraspecialPGroup p (G × (Fin k → Multiplicative (ZMod p))) := by
  obtain ⟨hfin, hP, hΦ, hcard, hZ⟩ := hG
  have hP_A : IsPGroup p (Fin k → Multiplicative (ZMod p)) := by
    refine IsPGroup.of_card (n := k) ?_
    rw [Nat.card_pi]
    simp
  have hPA : IsPGroup p (G × (Fin k → Multiplicative (ZMod p))) := by
    rintro ⟨g, a⟩
    obtain ⟨k₁, hk₁⟩ := hP g
    obtain ⟨k₂, hk₂⟩ := hP_A a
    refine ⟨max k₁ k₂, Prod.ext ?_ ?_⟩
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_left k₁ k₂)
      rw [Prod.pow_fst, hd, pow_add, pow_mul, hk₁, one_pow]; rfl
    · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (le_max_right k₁ k₂)
      rw [Prod.pow_snd, hd, pow_add, pow_mul, hk₂, one_pow]; rfl
  have hcomm_prod : commutator (G × (Fin k → Multiplicative (ZMod p))) =
      (commutator G).prod ⊥ := by
    refine le_antisymm ?_ ?_
    · rw [_root_.commutator_def, Subgroup.commutator_le]
      rintro ⟨g₁, a₁⟩ _ ⟨g₂, a₂⟩ _
      refine ⟨_root_.commutator_def G ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top g₁) (Subgroup.mem_top g₂), ?_⟩
      change ⁅(g₁, a₁), (g₂, a₂)⁆.2 = 1
      simp [commutatorElement_def]
    · rintro ⟨g, a⟩ ⟨hg, ha⟩
      change a = 1 at ha
      subst ha
      have hmap : (commutator G).map (MonoidHom.inl G (Fin k → Multiplicative (ZMod p))) ≤
          commutator (G × (Fin k → Multiplicative (ZMod p))) := by
        rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
        exact Subgroup.commutator_mono le_top le_top
      exact hmap ⟨g, hg, rfl⟩
  have hcard_prod : Nat.card ↥(commutator (G × (Fin k → Multiplicative (ZMod p)))) = p := by
    rw [hcomm_prod]
    let e : ↥((commutator G).prod (⊥ : Subgroup (Fin k → Multiplicative (ZMod p)))) ≃
        ↥(commutator G) :=
      { toFun := fun x ↦ ⟨x.1.1, x.2.1⟩
        invFun := fun x ↦ ⟨(x.1, 1), x.2, Subgroup.mem_bot.mpr rfl⟩
        left_inv := fun x ↦ Subtype.ext (Prod.ext rfl (Subgroup.mem_bot.mp x.2.2).symm)
        right_inv := fun _ ↦ rfl }
    exact (Nat.card_congr e).trans hcard
  have hZ_prod : commutator (G × (Fin k → Multiplicative (ZMod p))) ≤
      Subgroup.center (G × (Fin k → Multiplicative (ZMod p))) := by
    rw [hcomm_prod]
    rintro ⟨g, a⟩ ⟨hg, _⟩
    rw [Subgroup.mem_center_iff]
    rintro ⟨g', a'⟩
    exact Prod.ext (Subgroup.mem_center_iff.mp (hZ hg) g') (mul_comm a' a)
  have hΦ_prod : commutator (G × (Fin k → Multiplicative (ZMod p))) =
      frattini (G × (Fin k → Multiplicative (ZMod p))) := by
    refine le_antisymm hPA.commutator_le_frattini ?_
    rw [hPA.frattini_eq_top_agemo_sup_commutator]
    refine sup_le ?_ le_rfl
    rw [Subgroup.agemo_le_iff]
    rintro ⟨g, a⟩ _
    rw [hcomm_prod]
    refine ⟨?_, ?_⟩
    · have hag : (⊤ : Subgroup G).agemo p 1 ≤ commutator G :=
        hΦ ▸ hP.top_agemo_one_le_frattini
      exact (Subgroup.agemo_le_iff.mp hag) g trivial
    · change ((g, a) ^ p ^ 1).2 = 1
      funext i
      exact Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])
  exact ⟨inferInstance, hPA, hΦ_prod, hcard_prod, hZ_prod⟩

/-- Taking a direct product with $C_p^k$ preserves exponent $p$. -/
theorem exponent_prod_elemAbelian_of_exponent_eq_prime {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hexp : Monoid.exponent G = p) (k : ℕ) :
    Monoid.exponent (G × (Fin k → Multiplicative (ZMod p))) = p := by
  have hpow : ∀ x : G × (Fin k → Multiplicative (ZMod p)), x ^ p = 1 := by
    rintro ⟨g, a⟩
    refine Prod.ext ?_ ?_
    · rw [Prod.pow_fst]
      have hgp := Monoid.pow_exponent_eq_one g
      rw [hexp] at hgp
      exact hgp
    · rw [Prod.pow_snd]; funext i
      exact Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])
  refine Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one hpow) ?_
  have hdvd := Monoid.exponent_dvd_of_forall_pow_eq_one (G := G) fun g ↦
    congrArg Prod.fst (Monoid.pow_exponent_eq_one (g, (1 : Fin k → Multiplicative (ZMod p))))
  rw [hexp] at hdvd
  exact hdvd

/-- Taking a direct product with $C_p^k$ preserves exponent $p^2$. -/
theorem exponent_prod_elemAbelian_of_exponent_eq_prime_sq {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hexp : Monoid.exponent G = p ^ 2) (k : ℕ) :
    Monoid.exponent (G × (Fin k → Multiplicative (ZMod p))) = p ^ 2 := by
  have hpow : ∀ x : G × (Fin k → Multiplicative (ZMod p)), x ^ (p ^ 2) = 1 := by
    rintro ⟨g, a⟩
    refine Prod.ext ?_ ?_
    · rw [Prod.pow_fst, ← hexp]; exact Monoid.pow_exponent_eq_one g
    · rw [Prod.pow_snd]; funext i
      rw [Pi.pow_apply, sq, pow_mul]
      have hap : a i ^ p = 1 := Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])
      rw [hap, one_pow]; rfl
  refine Nat.dvd_antisymm (Monoid.exponent_dvd_of_forall_pow_eq_one hpow) ?_
  have hdvd := Monoid.exponent_dvd_of_forall_pow_eq_one (G := G) fun g ↦
    congrArg Prod.fst (Monoid.pow_exponent_eq_one (g, (1 : Fin k → Multiplicative (ZMod p))))
  rw [hexp] at hdvd
  exact hdvd

end OddFamilyStructure

/-! ### 3. Theorem 2.7: Exact Element Orders and $\psi(G)$ for Odd Primes -/

section Theorem2_7

private lemma card_prod_elemAbelian {p : ℕ} [Fact p.Prime] {G : Type*}
    {m : ℕ} (hcard : Nat.card G = p ^ m) (k : ℕ) :
    Nat.card (G × (Fin k → Multiplicative (ZMod p))) = p ^ (m + k) := by
  rw [Nat.card_prod, hcard, Nat.card_pi]
  simp [← pow_add]

private lemma odd_exp_sq_psi_algebra {p m : ℕ} {G : Type*} [Group G]
    (hm1 : 1 ≤ m)
    (hnp : exactOrderCount p G = p ^ (m - 1) - 1 ∧
      exactOrderCount (p ^ 2) G = (p - 1) * p ^ (m - 1))
    (hpsi : sumElementOrders G =
      1 + p * exactOrderCount p G + p ^ 2 * exactOrderCount (p ^ 2) G) :
    exactOrderCount p G = p ^ (m - 1) - 1 ∧
      exactOrderCount (p ^ 2) G = (p - 1) * p ^ (m - 1) ∧
      sumElementOrders G = (p - 1) * p ^ (m + 1) + p * (p ^ (m - 1) - 1) + 1 := by
  refine ⟨hnp.1, hnp.2, ?_⟩
  rw [hpsi, hnp.1, hnp.2]
  have hpow : p ^ 2 * ((p - 1) * p ^ (m - 1)) = (p - 1) * p ^ (m + 1) := by
    calc p ^ 2 * ((p - 1) * p ^ (m - 1)) = (p - 1) * (p ^ 2 * p ^ (m - 1)) := by ring
      _ = (p - 1) * p ^ (2 + (m - 1)) := by rw [← pow_add]
      _ = (p - 1) * p ^ (m + 1) := by congr 2; omega
  rw [hpow]
  omega

/-- **Theorem 2.7 (i)** (`main.tex` line 220): for $G = He_p^{\circ n}$ ($p$ odd prime, $n \ge 1$),
$n_p(G) = p^{2n+1} - 1$ and $\psi(G) = p^{2n+2} - p + 1$. -/
theorem theorem_2_7_i {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    exactOrderCount p (HePow p n) = p ^ (2 * n + 1) - 1 ∧
      sumElementOrders (HePow p n) = p ^ (2 * n + 2) - p + 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨hnp, hpsi⟩ := exactOrderCount_and_sumElementOrders_of_exponent_eq_prime
    (exponent_hePow hp2 hn)
  rw [natCard_hePow hn] at hnp
  refine ⟨hnp, ?_⟩
  rw [hpsi, hnp]
  have h1 : 1 ≤ p ^ (2 * n + 1) := Nat.one_le_pow _ _ hp.pos
  have hpow : p * p ^ (2 * n + 1) = p ^ (2 * n + 2) := by rw [← pow_succ']
  rw [Nat.mul_sub, Nat.mul_one, hpow]
  have hle : p ≤ p ^ (2 * n + 2) := by
    conv_lhs => rw [← pow_one p]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  omega

/-- **Theorem 2.7 (ii)** (`main.tex` line 221): for $G = M_{p^3}^{\circ n}$ ($p$ odd prime,
$n \ge 1$), $n_p(G) = p^{2n} - 1$, $n_{p^2}(G) = (p - 1) p^{2n}$, and
$\psi(G) = (p - 1) p^{2n+2} + p(p^{2n} - 1) + 1$. -/
theorem theorem_2_7_ii {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    exactOrderCount p (ModPow p n) = p ^ (2 * n) - 1 ∧
      exactOrderCount (p ^ 2) (ModPow p n) = (p - 1) * p ^ (2 * n) ∧
      sumElementOrders (ModPow p n) =
        (p - 1) * p ^ (2 * n + 2) + p * (p ^ (2 * n) - 1) + 1 := by
  have hexp := exponent_modPow (p := p) hn
  have hgen := IsExtraspecialPGroup.isGeneralizedExtraspecialPGroup
    (isExtraspecialPGroup_modPow (p := p) hn)
  have hcounts :=
    hgen.exactOrderCount_of_odd_of_exponent_eq_sq hp2 (natCard_modPow hn) (by omega) hexp
  have hpsi := (exactOrderCount_and_sumElementOrders_of_exponent_eq_prime_sq hexp).2
  have hres := odd_exp_sq_psi_algebra (m := 2 * n + 1) (by omega) hcounts hpsi
  simpa [show 2 * n + 1 - 1 = 2 * n by omega, show 2 * n + 1 + 1 = 2 * n + 2 by omega] using hres

/-- **Theorem 2.7 (iii)** (`main.tex` line 222): for $G = He_p^{\circ n} \circ C_{p^2}$ ($p$ odd
prime, $n \ge 1$), $n_p(G) = p^{2n+1} - 1$, $n_{p^2}(G) = (p - 1) p^{2n+1}$, and
$\psi(G) = (p - 1) p^{2n+3} + p(p^{2n+1} - 1) + 1$. -/
theorem theorem_2_7_iii {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hn : 1 ≤ n) :
    exactOrderCount p (HePowCp2 p n) = p ^ (2 * n + 1) - 1 ∧
      exactOrderCount (p ^ 2) (HePowCp2 p n) = (p - 1) * p ^ (2 * n + 1) ∧
      sumElementOrders (HePowCp2 p n) =
        (p - 1) * p ^ (2 * n + 3) + p * (p ^ (2 * n + 1) - 1) + 1 := by
  have hexp := exponent_hePowCp2 (p := p) hn
  have hcounts :=
    (isGeneralizedExtraspecialPGroup_hePowCp2 (p := p) hn).exactOrderCount_of_odd_of_exponent_eq_sq
      hp2 (natCard_hePowCp2 hn) (by omega) hexp
  have hpsi := (exactOrderCount_and_sumElementOrders_of_exponent_eq_prime_sq hexp).2
  have hres := odd_exp_sq_psi_algebra (by omega) hcounts hpsi
  simpa [show 2 * n + 2 - 1 = 2 * n + 1 by omega, show 2 * n + 2 + 1 = 2 * n + 3 by omega]
    using hres

/-- **Theorem 2.7 (iv)** (`main.tex` line 223): for $G = He_p^{\circ n} \times C_p^k$ ($p$ odd
prime, $n \ge 1, k \ge 0$), $n_p(G) = p^{2n+k+1} - 1$ and $\psi(G) = p^{2n+k+2} - p + 1$. -/
theorem theorem_2_7_iv {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hn : 1 ≤ n) (k : ℕ) :
    exactOrderCount p (HePow p n × (Fin k → Multiplicative (ZMod p))) =
        p ^ (2 * n + k + 1) - 1 ∧
      sumElementOrders (HePow p n × (Fin k → Multiplicative (ZMod p))) =
        p ^ (2 * n + k + 2) - p + 1 := by
  have hp : p.Prime := Fact.out
  obtain ⟨hnp, hpsi⟩ := exactOrderCount_and_sumElementOrders_of_exponent_eq_prime
    (exponent_prod_elemAbelian_of_exponent_eq_prime (exponent_hePow hp2 hn) k)
  rw [card_prod_elemAbelian (natCard_hePow hn) k,
    show 2 * n + 1 + k = 2 * n + k + 1 by omega] at hnp
  refine ⟨hnp, ?_⟩
  rw [hpsi, hnp]
  have h1 : 1 ≤ p ^ (2 * n + k + 1) := Nat.one_le_pow _ _ hp.pos
  have hpow : p * p ^ (2 * n + k + 1) = p ^ (2 * n + k + 2) := by rw [← pow_succ']
  rw [Nat.mul_sub, Nat.mul_one, hpow]
  have hle : p ≤ p ^ (2 * n + k + 2) := by
    conv_lhs => rw [← pow_one p]
    exact Nat.pow_le_pow_right hp.pos (by omega)
  omega

/-- **Theorem 2.7 (v)** (`main.tex` line 224): for $G = M_{p^3}^{\circ n} \times C_p^k$ ($p$ odd
prime, $n \ge 1, k \ge 0$), $n_p(G) = p^{2n+k} - 1$, $n_{p^2}(G) = (p - 1) p^{2n+k}$, and
$\psi(G) = (p - 1) p^{2n+k+2} + p(p^{2n+k} - 1) + 1$. -/
theorem theorem_2_7_v {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hn : 1 ≤ n) (k : ℕ) :
    exactOrderCount p (ModPow p n × (Fin k → Multiplicative (ZMod p))) =
        p ^ (2 * n + k) - 1 ∧
      exactOrderCount (p ^ 2) (ModPow p n × (Fin k → Multiplicative (ZMod p))) =
        (p - 1) * p ^ (2 * n + k) ∧
      sumElementOrders (ModPow p n × (Fin k → Multiplicative (ZMod p))) =
        (p - 1) * p ^ (2 * n + k + 2) + p * (p ^ (2 * n + k) - 1) + 1 := by
  have hG := (IsExtraspecialPGroup.isGeneralizedExtraspecialPGroup
    (isExtraspecialPGroup_modPow (p := p) hn)).prod_elemAbelian k
  have hcard := card_prod_elemAbelian (p := p) (natCard_modPow hn) k
  have hexp := exponent_prod_elemAbelian_of_exponent_eq_prime_sq (exponent_modPow (p := p) hn) k
  have hcounts := hG.exactOrderCount_of_odd_of_exponent_eq_sq hp2 hcard (by omega) hexp
  have hpsi := (exactOrderCount_and_sumElementOrders_of_exponent_eq_prime_sq hexp).2
  have hres := odd_exp_sq_psi_algebra (by omega) hcounts hpsi
  simpa [show 2 * n + 1 + k - 1 = 2 * n + k by omega,
    show 2 * n + 1 + k + 1 = 2 * n + k + 2 by omega] using hres

/-- **Theorem 2.7 (vi)** (`main.tex` line 225): for
$G = (He_p^{\circ n} \circ C_{p^2}) \times C_p^k$ ($p$ odd prime, $n \ge 1, k \ge 0$),
$n_p(G) = p^{2n+k+1} - 1$, $n_{p^2}(G) = (p - 1) p^{2n+k+1}$, and
$\psi(G) = (p - 1) p^{2n+k+3} + p(p^{2n+k+1} - 1) + 1$. -/
theorem theorem_2_7_vi {p n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hn : 1 ≤ n) (k : ℕ) :
    exactOrderCount p (HePowCp2 p n × (Fin k → Multiplicative (ZMod p))) =
        p ^ (2 * n + k + 1) - 1 ∧
      exactOrderCount (p ^ 2) (HePowCp2 p n × (Fin k → Multiplicative (ZMod p))) =
        (p - 1) * p ^ (2 * n + k + 1) ∧
      sumElementOrders (HePowCp2 p n × (Fin k → Multiplicative (ZMod p))) =
        (p - 1) * p ^ (2 * n + k + 3) + p * (p ^ (2 * n + k + 1) - 1) + 1 := by
  have hG := (isGeneralizedExtraspecialPGroup_hePowCp2 (p := p) hn).prod_elemAbelian k
  have hcard := card_prod_elemAbelian (natCard_hePowCp2 (p := p) hn) k
  have hexp := exponent_prod_elemAbelian_of_exponent_eq_prime_sq (exponent_hePowCp2 (p := p) hn) k
  have hcounts := hG.exactOrderCount_of_odd_of_exponent_eq_sq hp2 hcard (by omega) hexp
  have hpsi := (exactOrderCount_and_sumElementOrders_of_exponent_eq_prime_sq hexp).2
  have hres := odd_exp_sq_psi_algebra (by omega) hcounts hpsi
  simpa [show 2 * n + 2 + k - 1 = 2 * n + k + 1 by omega,
    show 2 * n + 2 + k + 1 = 2 * n + k + 3 by omega] using hres

end Theorem2_7

end Papers.arxiv_2405_04141

end
