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
public import Papers.arxiv_2405_08433.PrimeCubeAndCentralProduct
public import PaperLib.GroupTheory.Factorization.CentralProduct
public import PaperLib.GroupTheory.PGroup.Extraspecial
public import PaperLib.GroupTheory.PGroup.ExtraspecialPlusMinus

import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.Tactic

/-!
# Extraspecial $p$-Groups Do Not Have the Twisted-Unit Subgroup Property

This module formalizes the final Proposition of Section 3
(`main.tex`, lines 227–228 and line 260) of Chiara Nicotera, *"On
finite groups in which the twisted conjugacy classes of the unit element are subgroups"*
(`arXiv:2405.08433`), strictly under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

Using the symplectic commutator form `IsExtraspecialPGroup.commutatorForm` from
`PaperLib.GroupTheory.PGroup.Extraspecial`, any extraspecial $p$-group $G$ (without assuming
finiteness) peels off a non-abelian order-$p^3$ subgroup $H = \langle x, y \rangle$ with centralizer
$K = C_G(\{x, y\})$ forming an internal central product `H.IsInternalCentralProduct K` overlapping
in $H \cap K = Z(G)$. When $G$ is finite of order $p^{2m+1}$ with $m \ge 2$, $K$ is again an
extraspecial $p$-group of order $p^{2(m-1)+1}$ (giving the finite iterated central-product
decomposition cited at `main.tex:260`). Combining the order-$p^3$ lemma and central-product lifting
lemma from `Papers.arxiv_2405_08433.PrimeCubeAndCentralProduct` establishes the main Proposition
for every prime $p$.

## Main declarations

- **Symplectic central-product peeling (`main.tex:260`)**:
  `exists_centralProduct_order_prime_cube_of_isExtraspecialPGroup`,
  `exists_extraspecial_factor_peeling`.
- **Main Proposition (`main.tex:227–228, 260`)**:
  `proposition_extraspecial`, `proposition_extraspecial'`,
  `not_hasTwistedUnitSubgroupProperty_of_isExtraspecialPGroup`.
- **Intended-domain witnesses**:
  `not_hasTwistedUnitSubgroupProperty_heisenberg`,
  `not_hasTwistedUnitSubgroupProperty_extraspecialPlus`,
  `not_hasTwistedUnitSubgroupProperty_extraspecialMinus`,
  `extraspecial_intended_domain_witness`.

## Source correspondence

- `main.tex` (Section 3, lines 227–228 and 260):
  - Line 260 (central-product decomposition into non-abelian order-$p^3$ factors):
    `exists_centralProduct_order_prime_cube_of_isExtraspecialPGroup`,
    `exists_extraspecial_factor_peeling`.
  - Lines 227–228, 260 (Proposition): `proposition_extraspecial`, `proposition_extraspecial'`,
    `not_hasTwistedUnitSubgroupProperty_of_isExtraspecialPGroup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_08433

open scoped commutatorElement

section SymplecticPeeling

private lemma commutatorElement_inv_left_of_commutator_le_center {G : Type*} [Group G]
    (hc : commutator G ≤ Subgroup.center G) (x y : G) : ⁅x⁻¹, y⁆ = ⁅x, y⁆⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← commutatorElement_mul_left_of_commutator_le_center hc, inv_mul_cancel,
    commutatorElement_one_left]

private lemma commutatorElement_inv_right_of_commutator_le_center {G : Type*} [Group G]
    (hc : commutator G ≤ Subgroup.center G) (x y : G) : ⁅x, y⁻¹⁆ = ⁅x, y⁆⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← commutatorElement_mul_right_of_commutator_le_center hc, inv_mul_cancel,
    commutatorElement_one_right]

private lemma exists_noncommuting_pair_of_isExtraspecialPGroup {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hG : IsExtraspecialPGroup p G) :
    ∃ x y : G, ⁅x, y⁆ ≠ 1 := by
  by_contra! h
  exact hG.not_isMulCommutative
    (IsMulCommutative.of_comm fun x y ↦ commutatorElement_eq_one_iff_mul_comm.mp (h x y))

private lemma zmod_val_one_of_prime {p : ℕ} (hp : p.Prime) : (1 : ZMod p).val = 1 := by
  rw [← Nat.cast_one (R := ZMod p), ZMod.val_natCast, Nat.mod_eq_of_lt hp.one_lt]

private lemma quotient_pow_val_add {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (hpow : ∀ q : G, q ^ p = 1) (q : G) (a b : ZMod p) :
    q ^ a.val * q ^ b.val = q ^ (a + b).val := by
  have hdiv : p ∣ a.val + b.val - (a + b).val := by
    rw [← ZMod.natCast_eq_zero_iff]
    have hle : (a + b).val ≤ a.val + b.val := by
      rw [ZMod.val_add]
      exact Nat.mod_le _ p
    rw [Nat.cast_sub hle, Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val, sub_self]
  obtain ⟨k, hk⟩ := hdiv
  have hle : (a + b).val ≤ a.val + b.val := by
    rw [ZMod.val_add]
    exact Nat.mod_le _ p
  have hsum : a.val + b.val = (a + b).val + p * k := by omega
  rw [← pow_add, hsum, pow_add, pow_mul, hpow q, one_pow, mul_one]

private lemma quotient_pow_val_neg {G : Type*} [Group G] {p : ℕ} [Fact p.Prime]
    (hpow : ∀ q : G, q ^ p = 1) (q : G) (a : ZMod p) :
    (q ^ a.val)⁻¹ = q ^ (-a).val := by
  symm
  apply eq_inv_of_mul_eq_one_left
  rw [quotient_pow_val_add hpow q (-a) a, neg_add_cancel, ZMod.val_zero, pow_zero]

private lemma center_le_of_mem_center_ne_one {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) {H : Subgroup G} {z : G} (hz : z ∈ Subgroup.center G)
    (hz1 : z ≠ 1) (hzH : z ∈ H) : Subgroup.center G ≤ H := by
  obtain ⟨hP, hΦ, hZ, hcardZ⟩ := isExtraspecialPGroup_iff.mp hG
  have := hG.finite_center
  have hord : orderOf (⟨z, hz⟩ : Subgroup.center G) = p :=
    (Subgroup.orderOf_coe ⟨z, hz⟩).symm.trans
      (orderOf_eq_prime (hP.pow_prime_eq_one_of_mem_center hΦ hZ hz) hz1)
  have htop : Subgroup.zpowers (⟨z, hz⟩ : Subgroup.center G) = ⊤ :=
    Subgroup.eq_top_of_card_eq _ (by rw [Nat.card_zpowers, hord, hcardZ])
  intro w hw
  have hwmem : (⟨w, hw⟩ : Subgroup.center G) ∈ Subgroup.zpowers (⟨z, hz⟩ : Subgroup.center G) :=
    htop.symm ▸ Subgroup.mem_top _
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hwmem
  have hval : z ^ k = w := congrArg Subtype.val hk
  rw [← hval]
  exact zpow_mem hzH k

/-- **Symplectic central-product peeling** (without ambient finiteness): every extraspecial
`p`-group `G` (`p` prime) admits a non-abelian subgroup `H` of order `p ^ 3` and centralizer `K`
forming an internal central product `H.IsInternalCentralProduct K` with `H ⊓ K = Subgroup.center G`.
-/
theorem exists_centralProduct_order_prime_cube_of_isExtraspecialPGroup {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hG : IsExtraspecialPGroup p G) :
    ∃ H K : Subgroup G,
      H.IsInternalCentralProduct K ∧
      Nat.card H = p ^ 3 ∧
      ¬ IsMulCommutative H ∧
      H ⊓ K = Subgroup.center G := by
  have hp : p.Prime := Fact.out
  obtain ⟨hP, hΦ, hZ, hcardZ⟩ := isExtraspecialPGroup_iff.mp hG
  obtain ⟨x, y, hxy_ne⟩ := exists_noncommuting_pair_of_isExtraspecialPGroup hG
  let z : G := ⁅x, y⁆
  have hc_le : commutator G ≤ Subgroup.center G := hZ.le
  have hz : z ∈ Subgroup.center G :=
    hc_le (_root_.commutator_def G ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y))
  let H : Subgroup G := Subgroup.closure ({x, y} : Set G)
  let K : Subgroup G := Subgroup.centralizer ({x, y} : Set G)
  have hxH : x ∈ H := Subgroup.subset_closure (by simp)
  have hyH : y ∈ H := Subgroup.subset_closure (by simp)
  have hcomm : ∀ h ∈ H, ∀ k ∈ K, Commute h k := by
    intro h hh k hk
    have hsub : H ≤ Subgroup.centralizer ({k} : Set G) := by
      rw [Subgroup.closure_le]
      rintro s (hsx | hsy)
      · exact Subgroup.mem_centralizer_iff.mpr fun t ht ↦ by
          rw [Set.mem_singleton_iff.mp ht, hsx]
          exact (Subgroup.mem_centralizer_iff.mp hk x (by simp)).symm
      · exact Subgroup.mem_centralizer_iff.mpr fun t ht ↦ by
          rw [Set.mem_singleton_iff.mp ht, hsy]
          exact (Subgroup.mem_centralizer_iff.mp hk y (by simp)).symm
    exact (Subgroup.mem_centralizer_iff.mp (hsub hh) k rfl).symm
  have hsup : H ⊔ K = ⊤ := by
    let _ := hG.commGroupQuotientCenter
    let _ := hG.moduleZModAdditiveQuotientCenter
    let B := hG.commutatorForm hz hxy_ne
    rw [Subgroup.eq_top_iff']
    intro g
    let c₁ : ZMod p :=
      B (Additive.ofMul (g : G ⧸ Subgroup.center G))
        (Additive.ofMul (y : G ⧸ Subgroup.center G))
    let c₂ : ZMod p :=
      B (Additive.ofMul (x : G ⧸ Subgroup.center G))
        (Additive.ofMul (g : G ⧸ Subgroup.center G))
    let h : G := x ^ c₁.val * y ^ c₂.val
    have hhH : h ∈ H := mul_mem (pow_mem hxH c₁.val) (pow_mem hyH c₂.val)
    have hcomm_hy : ⁅h, y⁆ = ⁅g, y⁆ := by
      dsimp only [h]
      rw [commutatorElement_mul_left_of_commutator_le_center hc_le,
        commutatorElement_pow_left_of_commutator_le_center hc_le,
        commutatorElement_pow_left_of_commutator_le_center hc_le,
        commutatorElement_self, one_pow, mul_one]
      exact hG.pow_commutatorForm_val hz hxy_ne g y
    have hcomm_xh : ⁅x, h⁆ = ⁅x, g⁆ := by
      dsimp only [h]
      rw [commutatorElement_mul_right_of_commutator_le_center hc_le,
        commutatorElement_pow_right_of_commutator_le_center hc_le,
        commutatorElement_pow_right_of_commutator_le_center hc_le,
        commutatorElement_self, one_pow, one_mul]
      exact hG.pow_commutatorForm_val hz hxy_ne x g
    let k : G := h⁻¹ * g
    have hkK : k ∈ K := by
      rw [Subgroup.mem_centralizer_iff]
      rintro s (hsx | hsy)
      · rw [hsx]
        have hxk : ⁅x, k⁆ = 1 := by
          dsimp only [k]
          rw [commutatorElement_mul_right_of_commutator_le_center hc_le,
            commutatorElement_inv_right_of_commutator_le_center hc_le, hcomm_xh,
            inv_mul_cancel]
        exact commutatorElement_eq_one_iff_mul_comm.mp hxk
      · rw [hsy]
        have hky : ⁅k, y⁆ = 1 := by
          dsimp only [k]
          rw [commutatorElement_mul_left_of_commutator_le_center hc_le,
            commutatorElement_inv_left_of_commutator_le_center hc_le, hcomm_hy,
            inv_mul_cancel]
        exact (commutatorElement_eq_one_iff_mul_comm.mp hky).symm
    have hmul : h * k = g := by simp [k]
    rw [← hmul]
    exact mul_mem (Subgroup.mem_sup_left hhH) (Subgroup.mem_sup_right hkK)
  have hprod : H.IsInternalCentralProduct K :=
    Subgroup.IsInternalCentralProduct.of_sup_eq_top_of_commute hsup hcomm
  have hzH : z ∈ H := by
    change ⁅x, y⁆ ∈ H
    rw [commutatorElement_def]
    exact mul_mem (mul_mem (mul_mem hxH hyH) (inv_mem hxH)) (inv_mem hyH)
  have hZ_le_H : Subgroup.center G ≤ H := center_le_of_mem_center_ne_one hG hz hxy_ne hzH
  have hZ_le_K : Subgroup.center G ≤ K := by
    intro w hw
    rw [Subgroup.mem_centralizer_iff]
    intro s _
    exact Subgroup.mem_center_iff.mp hw s
  have hinf : H ⊓ K = Subgroup.center G :=
    le_antisymm hprod.inf_le_center (le_inf hZ_le_H hZ_le_K)
  have hH_nc : ¬ IsMulCommutative H := by
    intro hcommH
    have hxy_comm : (⟨x, hxH⟩ : H) * ⟨y, hyH⟩ = ⟨y, hyH⟩ * ⟨x, hxH⟩ :=
      @mul_comm' H _ hcommH ⟨x, hxH⟩ ⟨y, hyH⟩
    have hxy_eq : x * y = y * x := congrArg Subtype.val hxy_comm
    exact hxy_ne (commutatorElement_eq_one_iff_mul_comm.mpr hxy_eq)
  let π : H →* G ⧸ Subgroup.center G := (QuotientGroup.mk' (Subgroup.center G)).comp H.subtype
  have hker : π.ker = (Subgroup.center G).subgroupOf H := by
    ext h
    simp [π, MonoidHom.mem_ker, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf]
  have hker_card : Nat.card ↥π.ker = p := by
    rw [hker, Nat.card_congr (Subgroup.subgroupOfEquivOfLe hZ_le_H).toEquiv, hcardZ]
  let xq : G ⧸ Subgroup.center G := (x : G ⧸ Subgroup.center G)
  let yq : G ⧸ Subgroup.center G := (y : G ⧸ Subgroup.center G)
  let ψ : ZMod p × ZMod p → ↥π.range := fun ⟨i, j⟩ ↦
    ⟨π ⟨x ^ i.val * y ^ j.val, mul_mem (pow_mem hxH _) (pow_mem hyH _)⟩, ⟨_, rfl⟩⟩
  have hψ_inj : Function.Injective ψ := by
    have hord_z : orderOf z = p :=
      orderOf_eq_prime (hP.pow_prime_eq_one_of_mem_center hΦ hZ hz) hxy_ne
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    have hq :
        ((x ^ i₁.val * y ^ j₁.val : G) : G ⧸ Subgroup.center G) =
          ((x ^ i₂.val * y ^ j₂.val : G) : G ⧸ Subgroup.center G) := by
      have h1 :
          π ⟨x ^ i₁.val * y ^ j₁.val, mul_mem (pow_mem hxH _) (pow_mem hyH _)⟩ =
            π ⟨x ^ i₂.val * y ^ j₂.val, mul_mem (pow_mem hxH _) (pow_mem hyH _)⟩ :=
        congrArg Subtype.val h
      simpa [π] using h1
    have hmemZ :
        (x ^ i₁.val * y ^ j₁.val)⁻¹ * (x ^ i₂.val * y ^ j₂.val) ∈ Subgroup.center G :=
      QuotientGroup.eq.mp hq
    have hcy : ⁅x ^ i₁.val * y ^ j₁.val, y⁆ = ⁅x ^ i₂.val * y ^ j₂.val, y⁆ := by
      have h1 : ⁅(x ^ i₁.val * y ^ j₁.val)⁻¹ * (x ^ i₂.val * y ^ j₂.val), y⁆ = 1 :=
        commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hmemZ y).symm
      rw [commutatorElement_mul_left_of_commutator_le_center hc_le,
        commutatorElement_inv_left_of_commutator_le_center hc_le] at h1
      exact (inv_mul_eq_one.mp h1)
    have hcx : ⁅x, x ^ i₁.val * y ^ j₁.val⁆ = ⁅x, x ^ i₂.val * y ^ j₂.val⁆ := by
      have h1 : ⁅x, (x ^ i₁.val * y ^ j₁.val)⁻¹ * (x ^ i₂.val * y ^ j₂.val)⁆ = 1 :=
        commutatorElement_eq_one_iff_mul_comm.mpr (Subgroup.mem_center_iff.mp hmemZ x)
      rw [commutatorElement_mul_right_of_commutator_le_center hc_le,
        commutatorElement_inv_right_of_commutator_le_center hc_le] at h1
      exact (inv_mul_eq_one.mp h1)
    have hzy : ∀ i j : ZMod p, ⁅x ^ i.val * y ^ j.val, y⁆ = z ^ i.val := fun i j ↦ by
      rw [commutatorElement_mul_left_of_commutator_le_center hc_le,
        commutatorElement_pow_left_of_commutator_le_center hc_le,
        commutatorElement_pow_left_of_commutator_le_center hc_le,
        commutatorElement_self, one_pow, mul_one]
    have hzx : ∀ i j : ZMod p, ⁅x, x ^ i.val * y ^ j.val⁆ = z ^ j.val := fun i j ↦ by
      rw [commutatorElement_mul_right_of_commutator_le_center hc_le,
        commutatorElement_pow_right_of_commutator_le_center hc_le,
        commutatorElement_pow_right_of_commutator_le_center hc_le,
        commutatorElement_self, one_pow, one_mul]
    rw [hzy i₁ j₁, hzy i₂ j₂] at hcy
    rw [hzx i₁ j₁, hzx i₂ j₂] at hcx
    have hi_eq : i₁ = i₂ := by
      have hmod := pow_eq_pow_iff_modEq.mp hcy
      rw [Nat.ModEq, hord_z, Nat.mod_eq_of_lt (ZMod.val_lt i₁),
        Nat.mod_eq_of_lt (ZMod.val_lt i₂)] at hmod
      exact ZMod.val_injective p hmod
    have hj_eq : j₁ = j₂ := by
      have hmod := pow_eq_pow_iff_modEq.mp hcx
      rw [Nat.ModEq, hord_z, Nat.mod_eq_of_lt (ZMod.val_lt j₁),
        Nat.mod_eq_of_lt (ZMod.val_lt j₂)] at hmod
      exact ZMod.val_injective p hmod
    exact Prod.ext hi_eq hj_eq
  have hψ_surj : Function.Surjective ψ := by
    have hcomm_xy : Commute xq yq :=
      @mul_comm' _ _ hG.isMulCommutative_quotient_center xq yq
    have hpow_q : ∀ q : G ⧸ Subgroup.center G, q ^ p = 1 :=
      hG.quotient_center_pow_prime_eq_one
    let Q : Subgroup (G ⧸ Subgroup.center G) :=
      { carrier := {q | ∃ i j : ZMod p, xq ^ i.val * yq ^ j.val = q}
        one_mem' := ⟨0, 0, by simp⟩
        mul_mem' := by
          rintro _ _ ⟨i₁, j₁, rfl⟩ ⟨i₂, j₂, rfl⟩
          refine ⟨i₁ + i₂, j₁ + j₂, ?_⟩
          have hc : yq ^ j₁.val * xq ^ i₂.val = xq ^ i₂.val * yq ^ j₁.val :=
            ((hcomm_xy.pow_left i₂.val).pow_right j₁.val).symm.eq
          calc xq ^ (i₁ + i₂).val * yq ^ (j₁ + j₂).val
              = (xq ^ i₁.val * xq ^ i₂.val) * (yq ^ j₁.val * yq ^ j₂.val) := by
                  rw [quotient_pow_val_add hpow_q, quotient_pow_val_add hpow_q]
            _ = xq ^ i₁.val * (xq ^ i₂.val * yq ^ j₁.val) * yq ^ j₂.val := by
                  simp only [mul_assoc]
            _ = xq ^ i₁.val * (yq ^ j₁.val * xq ^ i₂.val) * yq ^ j₂.val := by rw [← hc]
            _ = (xq ^ i₁.val * yq ^ j₁.val) * (xq ^ i₂.val * yq ^ j₂.val) := by
                  simp only [mul_assoc]
        inv_mem' := by
          rintro _ ⟨i, j, rfl⟩
          refine ⟨-i, -j, ?_⟩
          have hc : (yq ^ j.val)⁻¹ * (xq ^ i.val)⁻¹ = (xq ^ i.val)⁻¹ * (yq ^ j.val)⁻¹ :=
            ((hcomm_xy.pow_left i.val).pow_right j.val).inv_left.inv_right.symm.eq
          calc xq ^ (-i).val * yq ^ (-j).val
              = (xq ^ i.val)⁻¹ * (yq ^ j.val)⁻¹ := by
                  rw [quotient_pow_val_neg hpow_q, quotient_pow_val_neg hpow_q]
            _ = (yq ^ j.val)⁻¹ * (xq ^ i.val)⁻¹ := hc.symm
            _ = (xq ^ i.val * yq ^ j.val)⁻¹ := (mul_inv_rev _ _).symm }
    have hHQ : H ≤ Q.comap (QuotientGroup.mk' (Subgroup.center G)) := by
      rw [Subgroup.closure_le]
      rintro s (rfl | rfl)
      · exact ⟨1, 0, by simp [zmod_val_one_of_prime hp, xq]⟩
      · exact ⟨0, 1, by simp [zmod_val_one_of_prime hp, yq]⟩
    rintro ⟨q, ⟨h, rfl⟩⟩
    obtain ⟨i, j, hij⟩ := hHQ h.2
    refine ⟨⟨i, j⟩, Subtype.ext ?_⟩
    change π ⟨x ^ i.val * y ^ j.val, mul_mem (pow_mem hxH _) (pow_mem hyH _)⟩ = π h
    simpa [π, xq, yq] using hij
  have hrange_card : Nat.card ↥π.range = p ^ 2 := by
    rw [← Nat.card_congr (Equiv.ofBijective ψ ⟨hψ_inj, hψ_surj⟩), Nat.card_prod,
      Nat.card_zmod, sq]
  have hH_card : Nat.card H = p ^ 3 := by
    have hlag := Subgroup.card_eq_card_quotient_mul_card_subgroup π.ker
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivRange π).toEquiv, hrange_card,
      hker_card] at hlag
    simpa [pow_succ, mul_assoc] using hlag
  exact ⟨H, K, hprod, hH_card, hH_nc, hinf⟩

/-- **Finite extraspecial central-product peeling** (`main.tex:260`, Leedham-Green–McKay
Lemma 2.2.9): a finite extraspecial `p`-group `G` of order `p ^ (2 * m + 1)` with `2 ≤ m`
decomposes as an internal central product `H.IsInternalCentralProduct K` where `H` is an
extraspecial `p`-group of order `p ^ 3` and `K` is an extraspecial `p`-group of order
`p ^ (2 * (m - 1) + 1)`, intersecting in `H ⊓ K = Subgroup.center G`. -/
theorem exists_extraspecial_factor_peeling {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsExtraspecialPGroup p G) {m : ℕ} (hm : 2 ≤ m) (hcard : Nat.card G = p ^ (2 * m + 1)) :
    ∃ H K : Subgroup G,
      H.IsInternalCentralProduct K ∧
      IsExtraspecialPGroup p H ∧
      Nat.card H = p ^ 3 ∧
      IsExtraspecialPGroup p K ∧
      Nat.card K = p ^ (2 * (m - 1) + 1) ∧
      H ⊓ K = Subgroup.center G := by
  have hp : p.Prime := Fact.out
  obtain ⟨hP, hΦ, hZ, hcardZ⟩ := isExtraspecialPGroup_iff.mp hG
  obtain ⟨H, K, hprod, hH_card, hH_nc, hinf⟩ :=
    exists_centralProduct_order_prime_cube_of_isExtraspecialPGroup hG
  have hH_esp : IsExtraspecialPGroup p H :=
    (isExtraspecialPGroup_iff_not_isMulCommutative_of_natCard_eq_prime_cube hH_card).mpr hH_nc
  have hK_card : Nat.card K = p ^ (2 * (m - 1) + 1) := by
    have hmul := hprod.natCard_mul_inf
    rw [hcard, hinf, hcardZ, hH_card] at hmul
    have hexp : 2 * m + 1 + 1 = 3 + (2 * (m - 1) + 1) := by omega
    have hlhs : p ^ (2 * m + 1) * p = p ^ 3 * p ^ (2 * (m - 1) + 1) := by
      rw [← pow_succ, hexp, pow_add]
    rw [hlhs] at hmul
    exact (Nat.mul_left_cancel (pow_pos hp.pos 3) hmul).symm
  have hK_pgroup : IsPGroup p K := hP.to_subgroup K
  have hZK_map : (Subgroup.center K).map K.subtype = Subgroup.center G := by
    rw [hprod.map_subtype_center_right]
    refine inf_eq_right.mpr fun z hz ↦ ?_
    rw [← hinf] at hz
    exact hz.2
  have hZK_card : Nat.card ↥(Subgroup.center K) = p := by
    rw [Nat.card_congr (Subgroup.equivMapOfInjective _ K.subtype K.subtype_injective).toEquiv,
      hZK_map, hcardZ]
  have hK_nc : ¬ IsMulCommutative K := by
    intro hcommK
    have hK_le_Z : K ≤ Subgroup.center G := by
      intro k hk
      have htop : Subgroup.centralizer ({k} : Set G) = ⊤ := by
        rw [eq_top_iff, ← hprod.isFactorization.sup_eq_top]
        refine sup_le (fun h hh ↦ ?_) (fun k' hk' ↦ ?_)
        · exact Subgroup.mem_centralizer_iff.mpr fun s hs ↦ by
            rw [Set.mem_singleton_iff.mp hs]
            exact (hprod.commute_of_mem hh hk).symm.eq
        · exact Subgroup.mem_centralizer_iff.mpr fun s hs ↦ by
            rw [Set.mem_singleton_iff.mp hs]
            exact congrArg Subtype.val (@mul_comm' K _ hcommK ⟨k, hk⟩ ⟨k', hk'⟩)
      exact (Subgroup.centralizer_eq_top_iff_subset.mp htop) rfl
    have hle_p : Nat.card K ≤ p := by
      rw [← hcardZ]
      exact Subgroup.card_le_of_le hK_le_Z
    rw [hK_card] at hle_p
    have hpow_le : p ^ 3 ≤ p ^ (2 * (m - 1) + 1) :=
      Nat.pow_le_pow_right hp.pos (by omega)
    have hp_lt_cube : p < p ^ 3 := by
      nth_rw 1 [← pow_one p]
      exact Nat.pow_lt_pow_right hp.one_lt (by omega)
    omega
  have hcommK_le : commutator K ≤ Subgroup.center K := by
    intro x hx
    have hmap : K.subtype x ∈ (commutator K).map K.subtype := Subgroup.mem_map_of_mem _ hx
    have hle_comm : (commutator K).map K.subtype ≤ commutator G := by
      rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    have hxZ : K.subtype x ∈ (Subgroup.center K).map K.subtype := by
      rw [hZK_map, ← hZ]
      exact hle_comm hmap
    obtain ⟨y, hy, hyx⟩ := Subgroup.mem_map.mp hxZ
    exact Subtype.coe_injective hyx ▸ hy
  have hcommK_ne : commutator K ≠ ⊥ := by
    intro hbot
    apply hK_nc
    have hq := (Subgroup.Normal.quotient_commutative_iff_commutator_le (N := ⊥)).mpr hbot.le
    exact IsMulCommutative.of_comm fun a b ↦
      (QuotientGroup.quotientBot (G := K)).symm.injective (by
        simp only [map_mul]
        exact @mul_comm' _ _ hq _ _)
  have hcommK_eq : commutator K = Subgroup.center K := by
    refine Subgroup.eq_of_le_of_card_ge hcommK_le ?_
    have : Finite ↥(Subgroup.center K) :=
      Nat.finite_of_card_ne_zero (hZK_card.trans_ne hp.ne_zero)
    have hdvd :
        Nat.card ↥(commutator K) ∣ Nat.card ↥(Subgroup.center K) :=
      Subgroup.card_dvd_of_le hcommK_le
    rw [hZK_card] at hdvd
    rcases hp.eq_one_or_self_of_dvd _ hdvd with h1 | hp_eq
    · exfalso
      apply hcommK_ne
      exact Subgroup.eq_bot_of_card_eq _ h1
    · rw [hZK_card, hp_eq]
  have hfrattK_eq : frattini K = commutator K := by
    refine le_antisymm ?_ hK_pgroup.commutator_le_frattini
    rw [hcommK_eq, hK_pgroup.frattini_le_iff]
    refine ⟨(Subgroup.Normal.quotient_commutative_iff_commutator_le
        (N := Subgroup.center K)).mpr hcommK_le, fun q ↦ ?_⟩
    obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    have hkp : (k : G) ^ p ∈ Subgroup.center G := hP.pow_prime_mem_center hΦ hZ k
    rw [← Subgroup.coe_pow, ← hZK_map, Subgroup.mem_map] at hkp
    obtain ⟨w, hw, hwk⟩ := hkp
    exact Subtype.coe_injective hwk ▸ hw
  exact ⟨H, K, hprod, hH_esp, hH_card,
    isExtraspecialPGroup_iff.mpr ⟨hK_pgroup, hfrattK_eq, hcommK_eq, hZK_card⟩, hK_card, hinf⟩

end SymplecticPeeling

section MainProposition

/-- **Proposition (`main.tex:227–228, 260`)**: for every prime `p` (`[Fact p.Prime]`) and
extraspecial `p`-group `G`, there exists an automorphism `φ : MulAut G` such that `[G, φ]` is not
a subgroup of `G`. -/
theorem proposition_extraspecial {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) :
    ∃ φ : MulAut G, ¬ IsTwistedUnitSubgroup φ.toMonoidHom := by
  obtain ⟨H, K, hprod, hH_card, hH_nc, _⟩ :=
    exists_centralProduct_order_prime_cube_of_isExtraspecialPGroup hG
  obtain ⟨φH, hφH_Z, hφH_not⟩ :=
    exists_aut_eqOn_center_not_isTwistedUnitSubgroup_of_card_eq_prime_cube hH_card hH_nc
  have hZ : ∀ z : H, (z : G) ∈ Subgroup.center G → φH z = z := by
    intro z hzG
    have hz_map : (z : G) ∈ (Subgroup.center H).map H.subtype := by
      rw [hprod.map_subtype_center_left]
      exact ⟨z.2, hzG⟩
    obtain ⟨w, hw, hwz⟩ := Subgroup.mem_map.mp hz_map
    have hzw : z = w := H.subtype_injective hwz.symm
    exact hzw ▸ hφH_Z w hw
  exact exists_aut_not_isTwistedUnitSubgroup_of_centralProduct hprod φH hZ hφH_not

/-- Unbundled-prime variant of `proposition_extraspecial` (`hp : p.Prime`). -/
theorem proposition_extraspecial' {p : ℕ} (hp : p.Prime) {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) :
    ∃ φ : MulAut G, ¬ IsTwistedUnitSubgroup φ.toMonoidHom := by
  have : Fact p.Prime := ⟨hp⟩
  exact proposition_extraspecial hG

/-- No extraspecial `p`-group `G` (`p` prime) has `HasTwistedUnitSubgroupProperty G`
(`main.tex:227–228`). -/
theorem not_hasTwistedUnitSubgroupProperty_of_isExtraspecialPGroup {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hG : IsExtraspecialPGroup p G) :
    ¬ HasTwistedUnitSubgroupProperty G := by
  intro h
  rw [hasTwistedUnitSubgroupProperty_iff] at h
  obtain ⟨φ, hnot⟩ := proposition_extraspecial hG
  exact hnot (h φ)

end MainProposition

section Witnesses

/-- Concrete witness: `TauCeti.HeisenbergGroup (ZMod p)` fails `HasTwistedUnitSubgroupProperty`
for every prime `p`. -/
theorem not_hasTwistedUnitSubgroupProperty_heisenberg (p : ℕ) [Fact p.Prime] :
    ¬ HasTwistedUnitSubgroupProperty (TauCeti.HeisenbergGroup (ZMod p)) :=
  not_hasTwistedUnitSubgroupProperty_of_isExtraspecialPGroup
    isExtraspecialPGroup_heisenbergGroup_zmod

/-- Concrete higher-order witness: `Group.ExtraspecialPlus p n` (order `p ^ (2 * n + 3)`) fails
`HasTwistedUnitSubgroupProperty` for every prime `p` and `n : ℕ`. -/
theorem not_hasTwistedUnitSubgroupProperty_extraspecialPlus (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ¬ HasTwistedUnitSubgroupProperty (Group.ExtraspecialPlus p n) :=
  not_hasTwistedUnitSubgroupProperty_of_isExtraspecialPGroup
    (Group.ExtraspecialPlus.isExtraspecialPGroup n)

/-- Concrete higher-order witness: `Group.ExtraspecialMinus p n` (order `p ^ (2 * n + 3)`) fails
`HasTwistedUnitSubgroupProperty` for every prime `p` and `n : ℕ`. -/
theorem not_hasTwistedUnitSubgroupProperty_extraspecialMinus (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ¬ HasTwistedUnitSubgroupProperty (Group.ExtraspecialMinus p n) :=
  not_hasTwistedUnitSubgroupProperty_of_isExtraspecialPGroup
    (Group.ExtraspecialMinus.isExtraspecialPGroup n)

/-- Joint intended-domain non-vacuity witness across order `8` (`DihedralGroup 4`,
`QuaternionGroup 2`), order `27` (`TauCeti.HeisenbergGroup (ZMod 3)`), and order `243 = 3 ^ 5`
(`Group.ExtraspecialPlus 3 1`, `Group.ExtraspecialMinus 3 1`). -/
theorem extraspecial_intended_domain_witness :
    (IsExtraspecialPGroup 2 (DihedralGroup 4) ∧
      ¬ HasTwistedUnitSubgroupProperty (DihedralGroup 4)) ∧
    (IsExtraspecialPGroup 2 (QuaternionGroup 2) ∧
      ¬ HasTwistedUnitSubgroupProperty (QuaternionGroup 2)) ∧
    (IsExtraspecialPGroup 3 (TauCeti.HeisenbergGroup (ZMod 3)) ∧
      ¬ HasTwistedUnitSubgroupProperty (TauCeti.HeisenbergGroup (ZMod 3))) ∧
    (IsExtraspecialPGroup 3 (Group.ExtraspecialPlus 3 1) ∧
      Nat.card (Group.ExtraspecialPlus 3 1) = 243 ∧
      ¬ HasTwistedUnitSubgroupProperty (Group.ExtraspecialPlus 3 1)) ∧
    (IsExtraspecialPGroup 3 (Group.ExtraspecialMinus 3 1) ∧
      Nat.card (Group.ExtraspecialMinus 3 1) = 243 ∧
      ¬ HasTwistedUnitSubgroupProperty (Group.ExtraspecialMinus 3 1)) := by
  have h2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h3 : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨⟨isExtraspecialPGroup_two_dihedralGroup_four,
      not_hasTwistedUnitSubgroupProperty_of_isExtraspecialPGroup
        isExtraspecialPGroup_two_dihedralGroup_four⟩,
    ⟨isExtraspecialPGroup_two_quaternionGroup_two,
      not_hasTwistedUnitSubgroupProperty_of_isExtraspecialPGroup
        isExtraspecialPGroup_two_quaternionGroup_two⟩,
    ⟨isExtraspecialPGroup_heisenbergGroup_zmod,
      not_hasTwistedUnitSubgroupProperty_heisenberg 3⟩,
    ⟨Group.ExtraspecialPlus.isExtraspecialPGroup 1,
      by rw [Group.ExtraspecialPlus.natCard 1]; decide,
      not_hasTwistedUnitSubgroupProperty_extraspecialPlus 3 1⟩,
    ⟨Group.ExtraspecialMinus.isExtraspecialPGroup 1,
      by rw [Group.ExtraspecialMinus.natCard 1]; decide,
      not_hasTwistedUnitSubgroupProperty_extraspecialMinus 3 1⟩⟩

end Witnesses

end Papers.arxiv_2405_08433
