module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marius Tărnăuceanu, "Finite groups with
   dense solitary subgroups", arXiv:2412.08782, https://arxiv.org/abs/2412.08782v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_08782.ZMGroup

import Mathlib.GroupTheory.SchurZassenhaus

/-!
# Zassenhaus's Classification Theorem for ZM-Groups

This module formalizes Zassenhaus's classification theorem (Huppert, *Endliche Gruppen* I,
Satz IV.2.11) used in Section 1 (lines 58–65) and Section 2 (Proof of Theorem 1.1, line 129) of
Marius Tărnăuceanu, *Finite groups with dense solitary subgroups* (`arXiv:2412.08782v1`): a group
$G$ is a ZM-group (`Group.IsZMGroup G`) if and only if $G$ is isomorphic to
$\mathrm{ZM}(m, n, r)$ for some triple $(m, n, r) \in \mathbb{N}^3$ satisfying
`ZMGroup.ValidParams m n r`.

## Main declarations

* `Papers.arxiv_2412_08782.ZMGroup.isZGroup_of_coprime_of_modEq`: coprime split extensions are
  $Z$-groups.
* `Papers.arxiv_2412_08782.ZMGroup.ValidParams.isZGroup`,
  `Papers.arxiv_2412_08782.ZMGroup.ValidParams.isZMGroup`: every `ZMGroup m n r` with valid
  parameters is a ZM-group.
* `Papers.arxiv_2412_08782.Group.isZMGroup_iff_exists_zmGroup`: Zassenhaus's classification
  theorem for ZM-groups.

## Source correspondence

* `main.tex` (`arXiv:2412.08782v1`):
  * Section 1, lines 58–65 and Section 2, line 129:
    `Group.isZMGroup_iff_exists_zmGroup`, `ZMGroup.ValidParams.isZMGroup`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2412_08782

open Subgroup
open scoped IsMulCommutative

namespace ZMGroup

/-- Whenever `0 < m`, `0 < n`, `m.Coprime n`, and `r ^ n ≡ 1 [MOD m]`, `ZMGroup m n r` is a
Z-group. -/
theorem isZGroup_of_coprime_of_modEq {m n r : ℕ} (hm : 0 < m) (hn : 0 < n)
    (hmn : m.Coprime n) (hr : r ^ n ≡ 1 [MOD m]) : IsZGroup (ZMGroup m n r) := by
  have : NeZero m := ⟨hm.ne'⟩
  have : NeZero n := ⟨hn.ne'⟩
  let u := scaleUnit m hn hr
  let hu := scaleUnit_pow m hn hr
  let e := mulEquivSplitMetacyclic hm hn u (val_scaleUnit m hn hr) hu
  have hcop : (Nat.card (Multiplicative (ZMod m))).Coprime
      (Nat.card (Multiplicative (ZMod n))) := by
    simpa [Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] using hmn
  have : IsZGroup (SplitMetacyclicGroup m n u hu) :=
    isZGroup_of_coprime SemidirectProduct.range_inl_eq_ker_rightHom.ge hcop
  exact IsZGroup.of_injective (f := e.toMonoidHom) e.injective

/-- Under `ValidParams m n r`, `ZMGroup m n r` is a Z-group. -/
theorem ValidParams.isZGroup {m n r : ℕ} (h : ValidParams m n r) : IsZGroup (ZMGroup m n r) :=
  isZGroup_of_coprime_of_modEq h.pos_m h.pos_n h.2.2.2.1 h.2.2.2.2.2

/-- Under `ValidParams m n r`, `ZMGroup m n r` is a ZM-group. -/
theorem ValidParams.isZMGroup {m n r : ℕ} (h : ValidParams m n r) :
    Group.IsZMGroup (ZMGroup m n r) :=
  ⟨h.finite, h.not_isMulCommutative, h.isZGroup⟩

end ZMGroup

namespace Group

/-- **Zassenhaus's Classification Theorem for ZM-Groups** (Huppert, *Endliche Gruppen* I,
Satz IV.2.11): a group `G` is a ZM-group if and only if it is isomorphic to `ZMGroup m n r` for
some natural numbers `m, n, r` satisfying `ZMGroup.ValidParams m n r`. -/
theorem isZMGroup_iff_exists_zmGroup {G : Type*} [Group G] :
    IsZMGroup G ↔
      ∃ m n r : ℕ, ZMGroup.ValidParams m n r ∧ Nonempty (G ≃* ZMGroup m n r) := by
  refine ⟨fun ⟨hfin, hncomm, hz⟩ ↦ ?_, ?_⟩
  · let N : Subgroup G := commutator G
    obtain ⟨H, hNH⟩ := Subgroup.exists_right_complement'_of_coprime
      (N := N) hz.coprime_commutator_index
    have hN_cyc : IsCyclic N := hz.isCyclic_commutator
    have hH_cyc : IsCyclic H :=
      isCyclic_of_surjective _ hNH.symm.QuotientMulEquiv.surjective
    let m : ℕ := Nat.card N; let n : ℕ := Nat.card H
    have hmn_card : m * n = Nat.card G := hNH.card_mul_card
    have hm_pos : 0 < m := Nat.card_pos; have hn_pos : 0 < n := Nat.card_pos
    have hm2 : 2 ≤ m := by
      have hN_ne : N ≠ ⊥ := by rwa [ne_eq, commutator_eq_bot_iff]
      have hm_ne_one : m ≠ 1 := fun h1 ↦ hN_ne ((Subgroup.eq_bot_iff_card N).mpr h1)
      omega
    have hmn_cop : m.Coprime n := by
      have hn_eq : n = N.index := by have := Subgroup.card_mul_index N; nlinarith
      exact hn_eq ▸ hz.coprime_commutator_index
    obtain ⟨xN, hxN⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hN_cyc
    obtain ⟨yH, hyH⟩ := isCyclic_iff_exists_zpowers_eq_top.mp hH_cyc
    let ga : G := xN.1; let gb : G := yH.1
    have hga_zpow : Subgroup.zpowers ga = N := by
      have hmap := congrArg (Subgroup.map N.subtype) hxN
      rwa [MonoidHom.map_zpowers, Subgroup.coe_subtype, Subgroup.map_top,
        Subgroup.range_subtype] at hmap
    have hgb_zpow : Subgroup.zpowers gb = H := by
      have hmap := congrArg (Subgroup.map H.subtype) hyH
      rwa [MonoidHom.map_zpowers, Subgroup.coe_subtype, Subgroup.map_top,
        Subgroup.range_subtype] at hmap
    have hord_a : orderOf ga = m := by rw [← Nat.card_zpowers, hga_zpow]
    have hord_b : orderOf gb = n := by rw [← Nat.card_zpowers, hgb_zpow]
    have hconj_mem : gb⁻¹ * ga * gb ∈ Subgroup.zpowers ga :=
      hga_zpow.symm ▸ Subgroup.Normal.conj_mem' inferInstance ga xN.2 gb
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hconj_mem
    let r : ℕ := (k % (m : ℤ)).toNat
    have hm_int_pos : (0 : ℤ) < (m : ℤ) := by exact_mod_cast hm_pos
    have hr_cast : (r : ℤ) = k % (m : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg k hm_int_pos.ne')
    have hga_m : ga ^ m = 1 := hord_a ▸ pow_orderOf_eq_one ga
    have hgb_n : gb ^ n = 1 := hord_b ▸ pow_orderOf_eq_one gb
    have hrel : gb⁻¹ * ga * gb = ga ^ r := by
      rw [← hk, ← zpow_natCast, hr_cast]
      conv_lhs => rw [← Int.mul_ediv_add_emod k (m : ℤ)]
      rw [zpow_add, zpow_mul, zpow_natCast, hga_m, one_zpow, one_mul]
    have hr1 : 1 ≤ r := by
      by_contra hlt; obtain hr0 : r = 0 := by omega
      rw [hr0, pow_zero] at hrel
      have hga1 : ga = 1 := by simpa [mul_assoc] using congrArg (fun z ↦ gb * z * gb⁻¹) hrel
      rw [hga1, orderOf_one] at hord_a; omega
    have hconj_pow : ∀ j : ℕ, (gb⁻¹) ^ j * ga * gb ^ j = ga ^ (r ^ j) := fun j ↦ by
      induction j with
      | zero => simp
      | succ j ih =>
        have hstep :
            (gb⁻¹) ^ (j + 1) * ga * gb ^ (j + 1) = gb⁻¹ * ((gb⁻¹) ^ j * ga * gb ^ j) * gb := by
          rw [pow_succ (gb⁻¹) j, pow_succ gb j]; group
        have hm : MulAut.conj gb⁻¹ (ga ^ (r ^ j)) = (gb⁻¹ * ga * gb) ^ (r ^ j) := by
          simpa [MulAut.conj_apply] using map_pow (MulAut.conj gb⁻¹) ga (r ^ j)
        rw [hstep, ih]; simpa [MulAut.conj_apply, hrel, ← pow_mul, ← pow_succ'] using hm
    have hmod : r ^ n ≡ 1 [MOD m] := by
      have hn_eq := hconj_pow n
      rw [inv_pow, hgb_n, inv_one, one_mul, mul_one] at hn_eq
      have hpow1 : ga ^ (r ^ n) = ga ^ 1 := by simpa using hn_eq.symm
      rwa [← hord_a, ← pow_eq_pow_iff_modEq]
    let φ : ZMGroup m n r →* G := ZMGroup.lift ga gb hga_m hgb_n hrel
    have hφ_surj : Function.Surjective φ := by
      rw [← MonoidHom.range_eq_top, eq_top_iff, ← hNH.sup_eq_top, sup_le_iff, ← hga_zpow,
        ← hgb_zpow, Subgroup.zpowers_le, Subgroup.zpowers_le]
      exact ⟨⟨ZMGroup.a m n r, ZMGroup.lift_a ga gb hga_m hgb_n hrel⟩,
        ⟨ZMGroup.b m n r, ZMGroup.lift_b ga gb hga_m hgb_n hrel⟩⟩
    have hfin_zm : Finite (ZMGroup m n r) := ZMGroup.finite_of_modEq hm_pos hn_pos hmod
    have hbij : Function.Bijective φ := by
      classical
      let _ := Fintype.ofFinite (ZMGroup m n r); let _ := Fintype.ofFinite G
      refine (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hφ_surj, ?_⟩
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ZMGroup.natCard_of_modEq hm_pos hn_pos hmod, hmn_card]
    let e₁ : ZMGroup m n r ≃* G := MulEquiv.ofBijective φ hbij
    let u := ZMGroup.scaleUnit m hn_pos hmod; let hu := ZMGroup.scaleUnit_pow m hn_pos hmod
    let e₃ : SplitMetacyclicGroup m n u hu ≃* G :=
      (ZMGroup.mulEquivSplitMetacyclic hm_pos hn_pos u
        (ZMGroup.val_scaleUnit m hn_pos hmod) hu).symm.trans e₁
    have hcomm_card : Nat.card (commutator (SplitMetacyclicGroup m n u hu)) = m := by
      have hmap : Subgroup.map e₃.toMonoidHom (commutator (SplitMetacyclicGroup m n u hu)) = N := by
        rw [_root_.commutator_def, Subgroup.map_commutator,
          Subgroup.map_top_of_surjective e₃.toMonoidHom e₃.surjective, ← _root_.commutator_def]
      have hcard_eq := Nat.card_congr
        (Subgroup.equivMapOfInjective (commutator (SplitMetacyclicGroup m n u hu))
          e₃.toMonoidHom e₃.injective).toEquiv
      rwa [hmap] at hcard_eq
    have hmr_cop : m.Coprime (r - 1) := by
      have : NeZero m := ⟨hm_pos.ne'⟩
      rw [SplitMetacyclicGroup.commutator_eq_zpowers, Nat.card_zpowers,
        orderOf_injective SemidirectProduct.inl SemidirectProduct.inl_injective] at hcomm_card
      change addOrderOf (((u : ZMod m) - 1)) = m at hcomm_card
      have hsub : ((u : ZMod m) - 1) = ((r - 1 : ℕ) : ZMod m) := by
        rw [ZMGroup.val_scaleUnit, Nat.cast_sub hr1, Nat.cast_one]
      rw [hsub, ZMod.addOrderOf_coe (r - 1) hm_pos.ne'] at hcomm_card
      have hmul_eq := Nat.div_mul_cancel (Nat.gcd_dvd_left m (r - 1))
      rw [hcomm_card] at hmul_eq; exact (by nlinarith : m.gcd (r - 1) = 1)
    exact ⟨m, n, r, ⟨hm2, hn_pos, hr1, hmn_cop, hmr_cop, hmod⟩, ⟨e₁.symm⟩⟩
  · rintro ⟨m, n, r, hv, ⟨e⟩⟩
    exact (isZMGroup_congr e).mpr hv.isZMGroup

end Group

end Papers.arxiv_2412_08782

end
