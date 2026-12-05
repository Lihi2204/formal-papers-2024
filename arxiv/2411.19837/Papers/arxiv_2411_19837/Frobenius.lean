module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eoghan Farrell, Chris Parker, "The
   connectivity of the normalising and permuting graph of a finite soluble group",
   arXiv:2411.19837, https://arxiv.org/abs/2411.19837. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Subgroup.TrivialIntersection
public import PaperLib.NumberTheory.GlobalBrauerAdmissibility.Metacyclic
public import Mathlib.GroupTheory.FixedPointFree
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.GroupTheory.Solvable
public import Mathlib.GroupTheory.Sylow
public import Papers.arxiv_2411_19837.Graphs

import PaperLib.GroupTheory.Finite.Fitting
import PaperLib.GroupTheory.PGroup.AgemoOhm
import PaperLib.GroupTheory.PGroup.ElemAbelian
import Mathlib.GroupTheory.SpecificGroups.ZGroup
import Papers.arxiv_2411_19837.AschbacherAbelian
import Papers.arxiv_2411_19837.Preliminaries
import Papers.arxiv_2411_19837.Thompson

/-!
# Frobenius Groups and Disconnected Normalising Graphs

This module formalizes Section 3 of Farrell and Parker (2024) on Frobenius groups and the
connectivity and diameter of their normalising graphs, completely under standard Lean axioms:

1. **Classical properties of Frobenius groups** (`frobenius_conj_fixedPointFree`,
   `frobenius_card_dvd_kernel_sub_one`, `frobenius_kernel_isNilpotent`,
   `frobenius_kernel_isMulCommutative_of_even`, `frobenius_sylow_of_odd_isCyclic`,
   `frobenius_sylow_two_isCyclic_or_quaternion`, `frobenius_complement_isMetacyclic_of_odd`,
   `frobenius_complement_existsUnique_involution_of_even`,
   `frobenius_complement_existsUnique_involution_mem_center_of_even`,
   `frobenius_subgroup_card_prime_mul_prime_isCyclic`, and bundled `frobenius_properties`).
2. **Normality of prime-order cyclic subgroups in odd-order soluble Frobenius complements**
   (`normal_zpowers_of_prime_order_of_odd_frobeniusComplement`).
3. **Connected components of disconnected normalising graphs of Frobenius groups**
   (`frobenius_not_adj_distinct_conjugates`,
   `frobenius_connectedComponents_of_not_preconnected`).
4. **Connectivity criterion and diameter bound for Frobenius groups**
   (`frobenius_not_preconnected_iff` and `frobenius_diam_le_four_of_preconnected`).

## Source correspondence

* `Normalising_and_Permuting_Graphs.tex`, Section 3:
  - Lemma `\label{Frobenius}` (i)–(vi): `frobenius_properties` and its component theorems.
  - Lemma `\label{odd sol frobenius}`: `normal_zpowers_of_prime_order_of_odd_frobeniusComplement`.
  - Lemma `\label{connected components}`: `frobenius_not_adj_distinct_conjugates`,
    `frobenius_connectedComponents_of_not_preconnected`.
  - Proposition `\label{disconnected}`: `frobenius_not_preconnected_iff`,
    `frobenius_diam_le_four_of_preconnected`.

## Formalization Notes

None (in the proof of Proposition `\label{disconnected}`, the even-order complement case of the
diameter bound is handled directly via the unique central involution of the complement, which
inverts every element of the abelian Frobenius kernel).
-/

public section

namespace Papers.arxiv_2411_19837

open Subgroup
open scoped Pointwise

/-! ### 0. Shared Private Helpers -/

private theorem nontrivial_of_ne_bot {G : Type*} [Group G] {H : Subgroup G} (hH : H ≠ ⊥) :
    Nontrivial ↥H := by
  obtain ⟨x, hx⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hH; exact ⟨⟨x, 1, hx⟩⟩

private def finCycleEquiv {p : ℕ} (hp : 0 < p) : Fin p ≃ Fin p where
  toFun i := ⟨((i : ℕ) + 1) % p, Nat.mod_lt _ hp⟩
  invFun i := ⟨((i : ℕ) + p - 1) % p, Nat.mod_lt _ hp⟩
  left_inv i := Fin.ext <| by
    dsimp; by_cases h : (i : ℕ) + 1 < p
    · rw [Nat.mod_eq_of_lt h, show (i : ℕ) + 1 + p - 1 = (i : ℕ) + p by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt]
    · rw [show (i : ℕ) + 1 = p by omega, Nat.mod_self, zero_add,
        Nat.mod_eq_of_lt (by omega : p - 1 < p)]; omega
  right_inv i := Fin.ext <| by
    dsimp; by_cases h : (i : ℕ) = 0
    · rw [h, zero_add, Nat.mod_eq_of_lt (by omega : p - 1 < p),
        show p - 1 + 1 = p by omega, Nat.mod_self]
    · rw [show (i : ℕ) + p - 1 = ((i : ℕ) - 1) + p by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : (i : ℕ) - 1 < p),
        show (i : ℕ) - 1 + 1 = (i : ℕ) by omega, Nat.mod_eq_of_lt i.isLt]

private theorem geom_sum_mul_sub_one (r m : ℕ) (hr : 1 ≤ r) :
    (r - 1) * ∑ i ∈ Finset.range m, r ^ i = r ^ m - 1 := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih, pow_succ']
    have h1 : 1 ≤ r ^ k := Nat.one_le_pow k r (by omega)
    have h2 : (r - 1) * r ^ k + r ^ k = r * r ^ k := by
      rw [show (r - 1) * r ^ k + r ^ k = (r - 1 + 1) * r ^ k by rw [add_mul, one_mul],
        Nat.sub_add_cancel hr]
    omega

private theorem mem_conj_smul_iff {G : Type*} [Group G] (g : G) (H : Subgroup G) (x : G) :
    x ∈ MulAut.conj g • H ↔ g⁻¹ * x * g ∈ H := by
  change x ∈ (H.map (MulAut.conj g).toMonoidHom) ↔ _
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
  exact ⟨fun ⟨h, hh, hEq⟩ ↦ by rw [← hEq, show g⁻¹ * (g * h * g⁻¹) * g = h by group]; exact hh,
    fun hx ↦ ⟨g⁻¹ * x * g, hx, by group⟩⟩

private theorem mem_conj_smul_conjIso {G : Type*} [Group G] (g : G) {H : Subgroup G}
    {x : NonTrivialElem G} (hx : x ∈ subgroupVerts H) :
    normalisingGraphConjIso g x ∈ subgroupVerts (MulAut.conj g • H) := by
  rw [mem_subgroupVerts, mem_conj_smul_iff]
  change g⁻¹ * (g * x.1 * g⁻¹) * g ∈ H
  rw [show g⁻¹ * (g * x.1 * g⁻¹) * g = x.1 by group]; exact hx

private theorem mem_of_conjIso_inv_conj_smul {G : Type*} [Group G] (g : G) {H : Subgroup G}
    {x : NonTrivialElem G} (hx : x ∈ subgroupVerts (MulAut.conj g • H)) :
    normalisingGraphConjIso g⁻¹ x ∈ subgroupVerts H := by
  change g⁻¹ * x.1 * (g⁻¹)⁻¹ ∈ H
  rw [show g⁻¹ * x.1 * (g⁻¹)⁻¹ = g⁻¹ * x.1 * g by group]
  exact (mem_conj_smul_iff g H x.1).mp hx

private theorem mem_of_walk_closed {V : Type*} {Γ : SimpleGraph V} {S : Set V}
    (hclosed : ∀ u v, u ∈ S → Γ.Adj u v → v ∈ S) {a b : V} (w : Γ.Walk a b) (ha : a ∈ S) :
    b ∈ S := by
  induction w with
  | nil => exact ha
  | cons hadj _ ih => exact ih (hclosed _ _ ha hadj)

private theorem sylow_card_of_card_prime_mul {H : Type*} [Group H] [Finite H] {p q : ℕ}
    [Fact p.Prime] (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hcard : Nat.card H = p * q)
    (P : Sylow p H) : Nat.card P = p := by
  rw [Sylow.card_eq_multiplicity P, hcard, Nat.factorization_mul hp.ne_zero hq.ne_zero,
    Finsupp.add_apply, hp.factorization, hq.factorization,
    Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne, add_zero, pow_one]

private theorem centerMap_normal_and_comm {G : Type*} [Group G] (K : Subgroup G) [K.Normal] :
    ((Subgroup.center K).map K.subtype).Normal ∧
      IsMulCommutative ↥((Subgroup.center K).map K.subtype) := by
  refine ⟨⟨fun x hx g ↦ ?_⟩, ⟨⟨fun a b ↦ ?_⟩⟩⟩
  · rcases Subgroup.mem_map.mp hx with ⟨a, ha, rfl⟩
    have hmap := Subgroup.characteristic_iff_map_eq.mp
      (inferInstance : (Subgroup.center K).Characteristic) (MulAut.conjNormal (H := K) g)
    exact Subgroup.mem_map_of_mem K.subtype
      (hmap ▸ Subgroup.mem_map_of_mem (MulAut.conjNormal (H := K) g).toMonoidHom ha)
  · rcases Subgroup.mem_map.mp a.2 with ⟨a', ha', ha_eq⟩
    rcases Subgroup.mem_map.mp b.2 with ⟨b', hb', hb_eq⟩
    apply Subtype.ext; change a.1 * b.1 = b.1 * a.1; rw [← ha_eq, ← hb_eq]
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp ha' b').symm

private def elemAbelianSub {G : Type*} [Group G] (Z : Subgroup G) (hZ : IsMulCommutative ↥Z)
    (p : ℕ) : Subgroup G where
  carrier := {x : G | x ∈ Z ∧ x ^ p = 1}
  one_mem' := ⟨Z.one_mem, one_pow p⟩
  mul_mem' {a b} ha hb := ⟨Z.mul_mem ha.1 hb.1, by
    rw [(show Commute a b from congrArg Subtype.val (hZ.1.1 ⟨a, ha.1⟩ ⟨b, hb.1⟩)).mul_pow,
      ha.2, hb.2, mul_one]⟩
  inv_mem' {a} ha := ⟨Z.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩

private theorem elemAbelianSub_isElemAbelian {G : Type*} [Group G] {Z : Subgroup G}
    (hZ : IsMulCommutative ↥Z) (p : ℕ) : (elemAbelianSub Z hZ p).IsElemAbelian p := by
  rw [Subgroup.isElemAbelian_iff]
  exact ⟨⟨⟨fun a b ↦ Subtype.ext (congrArg (fun u : Z ↦ (u : G))
    (hZ.1.1 ⟨a.1, a.2.1⟩ ⟨b.1, b.2.1⟩))⟩⟩, fun _ hx ↦ hx.2⟩

private theorem elemAbelianSub_normal {G : Type*} [Group G] {Z : Subgroup G} [Z.Normal]
    (hZ : IsMulCommutative ↥Z) (p : ℕ) : (elemAbelianSub Z hZ p).Normal :=
  ⟨fun x hx g ↦ ⟨‹Z.Normal›.conj_mem x hx.1 g, by rw [conj_pow, hx.2]; group⟩⟩

private theorem ohm_one_pow_eq_one_of_isMulCommutative {G : Type*} [Group G] {R : Subgroup G}
    (hR : IsMulCommutative ↥R) (r : ℕ) {x : G} (hx : x ∈ R.ohm r 1) : x ^ r = 1 := by
  have hle : R.ohm r 1 ≤ Subgroup.closure {y ∈ (R : Set G) | y ^ (r ^ 1) = 1} := by
    rw [← Subgroup.ohm_def]
  have hpow := (Subgroup.closure_induction (k := {y ∈ (R : Set G) | y ^ (r ^ 1) = 1})
    (p := fun y _ ↦ y ∈ R ∧ y ^ (r ^ 1) = 1) (fun _ hy ↦ hy) ⟨R.one_mem, one_pow _⟩
    (fun a b _ _ ha hb ↦ ⟨R.mul_mem ha.1 hb.1, by
      rw [(show Commute a b from congrArg Subtype.val (hR.1.1 ⟨a, ha.1⟩ ⟨b, hb.1⟩)).mul_pow,
        ha.2, hb.2, mul_one]⟩)
    (fun a _ ha ↦ ⟨R.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩) (hle hx)).2
  simpa [pow_one] using hpow

/-! ### 1. Properties of Frobenius Groups -/

/-- A Frobenius complement acts fixed-point-freely by conjugation on the Frobenius kernel. -/
theorem frobenius_conj_fixedPointFree {G : Type*} [Group G] [Finite G]
    {C : Subgroup G} (hC : TauCeti.IsFrobeniusComplement C) :
    let _ : (TauCeti.frobeniusKernelSubgroup hC.isTISubgroup).Normal :=
      TauCeti.frobeniusKernelSubgroup_normal hC.isTISubgroup
    ∀ c : C, c ≠ 1 →
      MonoidHom.FixedPointFree
        (MulAut.conjNormal (c : G) :
          MulAut (TauCeti.frobeniusKernelSubgroup hC.isTISubgroup)) := by
  let _ : (TauCeti.frobeniusKernelSubgroup hC.isTISubgroup).Normal :=
    TauCeti.frobeniusKernelSubgroup_normal hC.isTISubgroup
  intro _ c hc k hk
  by_contra hk1
  have hcG : (c : G) ≠ 1 := fun h1 ↦ hc (Subtype.ext h1)
  have hkG : (k : G) ≠ 1 := fun h1 ↦ hk1 (Subtype.ext h1)
  have hkK : (k : G) ∈ TauCeti.frobeniusKernel C :=
    TauCeti.coe_frobeniusKernelSubgroup hC.isTISubgroup ▸ k.2
  exact hC.isTISubgroup.conj_ne_self_of_mem_frobeniusKernel c.2 hcG hkK hkG
    (congrArg Subtype.val hk)

/-- The order of a Frobenius complement divides `|K| - 1`, where `K` is the Frobenius kernel. -/
theorem frobenius_card_dvd_kernel_sub_one {G : Type*} [Group G] [Finite G]
    {C : Subgroup G} (hC : TauCeti.IsFrobeniusComplement C) :
    Nat.card C ∣ Nat.card (TauCeti.frobeniusKernelSubgroup hC.isTISubgroup) - 1 :=
  TauCeti.card_dvd_card_frobeniusKernelSubgroup_sub_one hC.isTISubgroup

/-- The Frobenius kernel of a finite soluble Frobenius group is nilpotent. -/
theorem frobenius_kernel_isNilpotent {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {C : Subgroup G} (hC : TauCeti.IsFrobeniusComplement C) :
    Group.IsNilpotent (TauCeti.frobeniusKernelSubgroup hC.isTISubgroup) := by
  let K := TauCeti.frobeniusKernelSubgroup hC.isTISubgroup
  have hK_norm : K.Normal := TauCeti.frobeniusKernelSubgroup_normal hC.isTISubgroup
  obtain ⟨⟨x, hxC⟩, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hC.ne_bot
  obtain ⟨y, hy_ord, hy_zpow⟩ := exists_prime_order_mem_zpowers ⟨x, fun h ↦ hx1 (Subtype.ext h)⟩
  have hyC : y.1 ∈ C := (Subgroup.zpowers_le.mpr hxC) hy_zpow
  have hy_norm : y.1 ∈ Subgroup.normalizer (K : Set G) :=
    (Subgroup.normalizer_eq_top_iff.mpr hK_norm) ▸ Subgroup.mem_top y.1
  have hfpf : Subgroup.centralizer ({y.1} : Set G) ⊓ K = ⊥ := eq_bot_iff.mpr fun k hk ↦ by
    rw [Subgroup.mem_bot]
    by_contra hk1
    have hcomm : y.1 * k = k * y.1 :=
      Subgroup.mem_centralizer_iff.mp hk.1 y.1 (Set.mem_singleton y.1)
    have hkK : k ∈ TauCeti.frobeniusKernel C :=
      TauCeti.coe_frobeniusKernelSubgroup hC.isTISubgroup ▸ hk.2
    exact hC.isTISubgroup.conj_ne_self_of_mem_frobeniusKernel hyC y.2 hkK hk1
      (by rw [hcomm]; group)
  exact (isNilpotent_subgroup_of_fixedPointFree_conj hy_norm hy_ord hfpf).1

/-- If a Frobenius complement has even order, then the Frobenius kernel is abelian. -/
theorem frobenius_kernel_isMulCommutative_of_even {G : Type*} [Group G] [Finite G]
    {C : Subgroup G} (hC : TauCeti.IsFrobeniusComplement C) (heven : Even (Nat.card C)) :
    IsMulCommutative (TauCeti.frobeniusKernelSubgroup hC.isTISubgroup) :=
  hC.isMulCommutative_frobeniusKernelSubgroup_of_even_card heven

/-- Every Sylow `p`-subgroup of a Frobenius complement for an odd prime `p` is cyclic. -/
theorem frobenius_sylow_of_odd_isCyclic {G : Type*} [Group G] [Finite G]
    {C : Subgroup G} (hC : TauCeti.IsFrobeniusComplement C)
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (P : Sylow p C) :
    IsCyclic P :=
  hC.isCyclic_sylow_of_odd hp P

/-- Every Sylow `2`-subgroup of a Frobenius complement is cyclic or generalized quaternion. -/
theorem frobenius_sylow_two_isCyclic_or_quaternion {G : Type*} [Group G] [Finite G]
    {C : Subgroup G} (hC : TauCeti.IsFrobeniusComplement C) (P : Sylow 2 C) :
    IsCyclic P ∨ ∃ k : ℕ, 1 ≤ k ∧ Nonempty (P ≃* QuaternionGroup (2 ^ k)) :=
  hC.isCyclic_or_quaternion_sylow_two P

/-- Every Frobenius complement of odd order is metacyclic. -/
theorem frobenius_complement_isMetacyclic_of_odd {G : Type*} [Group G] [Finite G]
    {C : Subgroup G} (hC : TauCeti.IsFrobeniusComplement C) (hodd : Odd (Nat.card C)) :
    Group.IsMetacyclic C := by
  have : IsZGroup C := hC.isZGroup_of_odd_card hodd
  obtain ⟨N, H, φ, e, hH_cyc, hN_cyc, _⟩ := isZGroup_iff_exists_mulEquiv.mp this
  have hker : (SemidirectProduct.rightHom (N := ↥N) (G := ↥H) (φ := φ)).ker ≤
      (SemidirectProduct.inl (N := ↥N) (G := ↥H) (φ := φ)).range :=
    fun ⟨n, _⟩ hh ↦ ⟨n, SemidirectProduct.ext rfl (MonoidHom.mem_ker.mp hh).symm⟩
  have hsd : Group.IsMetacyclic (↥N ⋊[φ] ↥H) :=
    Group.IsMetacyclic.of_ker_le_range SemidirectProduct.inl SemidirectProduct.rightHom hker
  exact Group.IsMetacyclic.of_mulEquiv e.symm

private theorem frobenius_conj_eq_inv_of_orderOf_two {G : Type*} [Group G] [Finite G]
    {C : Subgroup G} (hC : TauCeti.IsFrobeniusComplement C) {t : C} (ht : orderOf t = 2) :
    ∀ k ∈ TauCeti.frobeniusKernelSubgroup hC.isTISubgroup, (t : G) * k * (t : G)⁻¹ = k⁻¹ := by
  let K := TauCeti.frobeniusKernelSubgroup hC.isTISubgroup
  let _ : K.Normal := TauCeti.frobeniusKernelSubgroup_normal hC.isTISubgroup
  have ht_ne : t ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at ht; omega
  have ht_sq : (t : G) * (t : G) = 1 := by
    simpa [sq] using congrArg Subtype.val (ht ▸ pow_orderOf_eq_one t : t ^ 2 = 1)
  have hfpf := frobenius_conj_fixedPointFree hC t ht_ne
  have hinv : Function.Involutive (MulAut.conjNormal (t : G) : MulAut K) := fun x ↦
    Subtype.ext <| by
      change (t : G) * ((t : G) * (x : G) * (t : G)⁻¹) * (t : G)⁻¹ = (x : G)
      calc (t : G) * ((t : G) * (x : G) * (t : G)⁻¹) * (t : G)⁻¹
          = ((t : G) * (t : G)) * (x : G) * ((t : G) * (t : G))⁻¹ := by group
        _ = (x : G) := by rw [ht_sq]; group
  have hcoe := hfpf.coe_eq_inv_of_involutive hinv
  exact fun k hk ↦ congrArg Subtype.val (congrFun hcoe ⟨k, hk⟩)

/-- A Frobenius complement of even order possesses a unique involution. -/
theorem frobenius_complement_existsUnique_involution_of_even {G : Type*} [Group G] [Finite G]
    {C : Subgroup G} (hC : TauCeti.IsFrobeniusComplement C) (heven : Even (Nat.card C)) :
    ∃! t : C, orderOf t = 2 := by
  let K := TauCeti.frobeniusKernelSubgroup hC.isTISubgroup
  have hK_ne : K ≠ ⊥ := TauCeti.frobeniusKernelSubgroup_ne_bot hC.isTISubgroup hC.ne_top
  let _ := Fintype.ofFinite C
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h2 : 2 ∣ Fintype.card C := by
    rw [← Nat.card_eq_fintype_card]; exact even_iff_two_dvd.mp heven
  obtain ⟨t, ht_ord⟩ := exists_prime_orderOf_dvd_card 2 h2 (G := C)
  refine ⟨t, ht_ord, fun s hs_ord ↦ ?_⟩
  have ht_inv := frobenius_conj_eq_inv_of_orderOf_two hC ht_ord
  have hs_inv := frobenius_conj_eq_inv_of_orderOf_two hC hs_ord
  have hst : s * t = 1 := by
    by_contra hne
    obtain ⟨⟨k, hkK⟩, hk1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hK_ne
    have hfix : ((s * t : C) : G) * k * ((s * t : C) : G)⁻¹ = k := by
      calc ((s * t : C) : G) * k * ((s * t : C) : G)⁻¹
          = (s : G) * ((t : G) * k * (t : G)⁻¹) * (s : G)⁻¹ := by
            simp only [Subgroup.coe_mul]; group
        _ = (s : G) * k⁻¹ * (s : G)⁻¹ := by rw [ht_inv k hkK]
        _ = k⁻¹⁻¹ := hs_inv k⁻¹ (K.inv_mem hkK)
        _ = k := inv_inv k
    let _ : K.Normal := TauCeti.frobeniusKernelSubgroup_normal hC.isTISubgroup
    exact hk1 (frobenius_conj_fixedPointFree hC (s * t) hne ⟨k, hkK⟩ (Subtype.ext hfix))
  have ht_sq : t * t = 1 := by simpa [sq] using (ht_ord ▸ pow_orderOf_eq_one t : t ^ 2 = 1)
  calc s = s * (t * t) := by rw [ht_sq, mul_one]
    _ = (s * t) * t := by group
    _ = t := by rw [hst, one_mul]

/-- An even-order Frobenius complement possesses a unique involution, and every involution of it
lies in its centre. -/
theorem frobenius_complement_existsUnique_involution_mem_center_of_even {G : Type*} [Group G]
    [Finite G] {C : Subgroup G} (hC : TauCeti.IsFrobeniusComplement C)
    (heven : Even (Nat.card C)) :
    (∃! t : C, orderOf t = 2) ∧ ∀ t : C, orderOf t = 2 → t ∈ Subgroup.center C := by
  obtain ⟨t, ht_ord, ht_uniq⟩ := frobenius_complement_existsUnique_involution_of_even hC heven
  have ht_center : t ∈ Subgroup.center C := Subgroup.mem_center_iff.mpr fun c ↦ by
    have hconj_eq : c * t * c⁻¹ = t := ht_uniq (c * t * c⁻¹) <| by
      change orderOf (MulAut.conj c t) = 2
      rw [MulEquiv.orderOf_eq, ht_ord]
    calc c * t = (c * t * c⁻¹) * c := by group
      _ = t * c := by rw [hconj_eq]
  refine ⟨⟨t, ht_ord, ht_uniq⟩, fun s hs_ord ↦ ?_⟩
  rwa [ht_uniq s hs_ord]

private theorem sylow_normal_of_card_prime_mul_prime {H : Type*} [Group H] [Finite H]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q) (hcard : Nat.card H = p * q)
    (Q : Sylow q H) : (Q : Subgroup H).Normal := by
  have : Fact q.Prime := ⟨hq⟩
  have hQ_card : Nat.card Q = q :=
    sylow_card_of_card_prime_mul hq hp (ne_of_lt hpq).symm (hcard.trans (mul_comm p q)) Q
  have hQ_idx : (Q : Subgroup H).index = p := by
    have hlag := Subgroup.card_mul_index (Q : Subgroup H); rw [hQ_card, hcard] at hlag
    exact mul_left_cancel₀ hq.ne_zero (by rw [hlag, mul_comm])
  have hsylow_dvd : Nat.card (Sylow q H) ∣ p := by
    have h1 : Nat.card (Sylow q H) = (Subgroup.normalizer (Q : Set H)).index := by
      rw [Nat.card_congr Q.equivQuotientNormalizer]; rfl
    rw [h1, ← hQ_idx]; exact Subgroup.index_dvd_of_le Subgroup.le_normalizer
  have hsylow_one : Nat.card (Sylow q H) = 1 := by
    rcases hp.eq_one_or_self_of_dvd _ hsylow_dvd with h1 | hp_eq
    · exact h1
    · exfalso
      have hmod := card_sylow_modEq_one q H; rw [hp_eq] at hmod
      have hle : q ≤ p - 1 :=
        Nat.le_of_dvd (by have := hp.two_le; omega) ((Nat.modEq_iff_dvd' hp.one_le).mp hmod.symm)
      omega
  have : Subsingleton (Sylow q H) := (Nat.card_eq_one_iff_unique.mp hsylow_one).1
  exact Sylow.normal_of_subsingleton Q

private theorem frobenius_subgroup_card_prime_mul_prime_isCyclic_lt {G : Type*} [Group G]
    [Finite G] [Group.IsSolvable G] {C H : Subgroup G} (hC : TauCeti.IsFrobeniusComplement C)
    (hHC : H ≤ C) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p < q)
    (hcard : Nat.card H = p * q) : IsCyclic H := by
  have : Fact p.Prime := ⟨hp⟩
  have : Fact q.Prime := ⟨hq⟩
  have hne : p ≠ q := ne_of_lt hpq
  obtain ⟨Q⟩ := Sylow.nonempty (p := q) (G := H)
  obtain ⟨X⟩ := Sylow.nonempty (p := p) (G := H)
  have hQ_norm : (Q : Subgroup H).Normal :=
    sylow_normal_of_card_prime_mul_prime hp hq hpq hcard Q
  have hQ_card : Nat.card Q = q :=
    sylow_card_of_card_prime_mul hq hp hne.symm (hcard.trans (mul_comm p q)) Q
  have hX_card : Nat.card X = p := sylow_card_of_card_prime_mul hp hq hne hcard X
  have : IsCyclic Q := isCyclic_of_prime_card hQ_card
  have : IsMulCommutative Q := inferInstance
  let φ : X →* MulAut Q :=
    (MulAut.conjNormal (H := (Q : Subgroup H))).comp (X : Subgroup H).subtype
  by_contra hnc
  have hφ_inj : Function.Injective φ := by
    rw [← MonoidHom.ker_eq_bot_iff]
    rcases hp.eq_one_or_self_of_dvd _ (hX_card ▸ Subgroup.card_subgroup_dvd_card φ.ker) with
      h1 | htop
    · exact Subgroup.eq_bot_of_card_eq φ.ker h1
    · exfalso
      have hker_top : φ.ker = ⊤ := Subgroup.eq_top_of_card_eq φ.ker (htop.trans hX_card.symm)
      obtain ⟨q₀, hq₀_ord, _⟩ := exists_generator_of_prime_card hq hQ_card
      obtain ⟨x₀, hx₀_ord, _⟩ := exists_generator_of_prime_card hp hX_card
      have hfix : φ x₀ q₀ = q₀ :=
        DFunLike.congr_fun (MonoidHom.mem_ker.mp (hker_top.symm ▸ Subgroup.mem_top x₀)) q₀
      have hcomm : Commute (q₀ : H) (x₀ : H) := by
        have hconj : (x₀ : H) * (q₀ : H) * (x₀ : H)⁻¹ = (q₀ : H) := by
          simpa [φ] using congrArg Subtype.val hfix
        change (q₀ : H) * (x₀ : H) = (x₀ : H) * (q₀ : H)
        calc (q₀ : H) * (x₀ : H) = ((x₀ : H) * (q₀ : H) * (x₀ : H)⁻¹) * (x₀ : H) := by rw [hconj]
          _ = (x₀ : H) * (q₀ : H) := by group
      have hq₀H : orderOf (q₀ : H) = q := by rw [Subgroup.orderOf_coe, hq₀_ord]
      have hx₀H : orderOf (x₀ : H) = p := by rw [Subgroup.orderOf_coe, hx₀_ord]
      have hcop : Nat.Coprime (orderOf (q₀ : H)) (orderOf (x₀ : H)) := by
        rw [hq₀H, hx₀H]; exact (Nat.coprime_primes hq hp).mpr hne.symm
      have hord_mul : orderOf ((q₀ : H) * (x₀ : H)) = Nat.card H := by
        rw [hcomm.orderOf_mul_eq_mul_orderOf_of_coprime hcop, hq₀H, hx₀H, hcard, mul_comm]
      exact hnc (isCyclic_of_orderOf_eq_card _ hord_mul)
  let liftQX : Q ⋊[φ] X →* H :=
    SemidirectProduct.lift (Q : Subgroup H).subtype (X : Subgroup H).subtype fun _ ↦
      MonoidHom.ext fun _ ↦ by simp [φ]
  have hQX_inf : (Q : Subgroup H) ⊓ (X : Subgroup H) = ⊥ := eq_bot_iff.mpr fun h hh ↦ by
    rw [Subgroup.mem_bot]
    have hd₁ : orderOf h ∣ q := by
      have h1 := orderOf_dvd_natCard (⟨h, hh.1⟩ : (Q : Subgroup H))
      rw [← Subgroup.orderOf_coe (⟨h, hh.1⟩ : (Q : Subgroup H)), hQ_card] at h1
      exact h1
    have hd₂ : orderOf h ∣ p := by
      have h2 := orderOf_dvd_natCard (⟨h, hh.2⟩ : (X : Subgroup H))
      rw [← Subgroup.orderOf_coe (⟨h, hh.2⟩ : (X : Subgroup H)), hX_card] at h2
      exact h2
    have hcop : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr hne.symm
    exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp (hcop.gcd_eq_one ▸ Nat.dvd_gcd hd₁ hd₂))
  have hlift_inj : Function.Injective liftQX := (injective_iff_map_eq_one liftQX).mpr fun ⟨a, b⟩ h ↦
    by
      have hmul : (a : H) * (b : H) = 1 := h
      have ha1 : a = 1 := Subtype.ext <| Subgroup.mem_bot.mp <|
        hQX_inf ▸ ⟨a.2, (eq_inv_of_mul_eq_one_left hmul).symm ▸ (X : Subgroup H).inv_mem b.2⟩
      exact SemidirectProduct.ext ha1 (Subtype.ext (by simpa [ha1] using hmul))
  let K := TauCeti.frobeniusKernelSubgroup hC.isTISubgroup
  have hK_norm : K.Normal := TauCeti.frobeniusKernelSubgroup_normal hC.isTISubgroup
  have : Nontrivial ↥K :=
    nontrivial_of_ne_bot (TauCeti.frobeniusKernelSubgroup_ne_bot hC.isTISubgroup hC.ne_top)
  have : Group.IsNilpotent K := frobenius_kernel_isNilpotent hC
  have hZK_nontriv : Nontrivial ↥(Subgroup.center K) :=
    nontrivial_of_ne_bot (Group.IsNilpotent.center_ne_bot K)
  have hZK_ne1 : Nat.card ↥(Subgroup.center K) ≠ 1 :=
    (Finite.one_lt_card_iff_nontrivial.mpr hZK_nontriv).ne'
  obtain ⟨s, hs_prime, hs_dvd⟩ := Nat.exists_prime_and_dvd hZK_ne1
  have : Fact s.Prime := ⟨hs_prime⟩
  have hcop_CK : Nat.Coprime (Nat.card C) (Nat.card K) :=
    TauCeti.coprime_card_card_frobeniusKernelSubgroup hC.isTISubgroup
  have hs_dvd_K : s ∣ Nat.card K :=
    hs_dvd.trans (Subgroup.card_subgroup_dvd_card (Subgroup.center K))
  have hq_dvd_C : q ∣ Nat.card C := by
    have h1 : q ∣ Nat.card H := ⟨p, by rw [hcard, mul_comm]⟩
    have h2 : Nat.card H ∣ Nat.card C := by
      rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHC).toEquiv]
      exact Subgroup.card_subgroup_dvd_card (H.subgroupOf C)
    exact h1.trans h2
  have hsq : s ≠ q := fun h ↦ hs_prime.ne_one <| Nat.dvd_one.mp <|
    hcop_CK.gcd_eq_one ▸ Nat.dvd_gcd (h ▸ hq_dvd_C) hs_dvd_K
  let ZG : Subgroup G := (Subgroup.center K).map K.subtype
  have ⟨hZG_norm, hZG_comm⟩ := centerMap_normal_and_comm K
  let N : Subgroup G := elemAbelianSub ZG hZG_comm s
  have hN_le_K : N ≤ K := fun _ hx ↦ by
    rcases Subgroup.mem_map.mp hx.1 with ⟨a, _, rfl⟩; exact a.2
  have hN_ea : N.IsElemAbelian s := elemAbelianSub_isElemAbelian hZG_comm s
  have hN_norm : N.Normal := elemAbelianSub_normal hZG_comm s
  have hN_ne : N ≠ ⊥ := by
    let _ := Fintype.ofFinite (Subgroup.center K)
    rw [Nat.card_eq_fintype_card] at hs_dvd
    obtain ⟨z, hz_ord⟩ := exists_prime_orderOf_dvd_card s hs_dvd (G := Subgroup.center K)
    have hz_ne : (z.1 : G) ≠ 1 := fun h1 ↦ hs_prime.ne_one <| by
      have : z = 1 := Subtype.ext (Subtype.ext h1)
      rw [this, orderOf_one] at hz_ord; exact hz_ord.symm
    have hz_pow_s : z ^ s = 1 := hz_ord ▸ pow_orderOf_eq_one z
    have hz_pow : (z.1 : G) ^ s = 1 := congrArg (fun u : Subgroup.center K ↦ (u.1 : G)) hz_pow_s
    exact fun hbot ↦ hz_ne (Subgroup.mem_bot.mp
      (hbot ▸ (⟨Subgroup.mem_map_of_mem K.subtype z.2, hz_pow⟩ : (z.1 : G) ∈ N)))
  let ψH : H →* MulAut ↥N := (MulAut.conjNormal (H := N)).comp H.subtype
  have hψH_inj : Function.Injective ψH := (injective_iff_map_eq_one ψH).mpr fun h hh ↦ by
    obtain ⟨⟨m, hmN⟩, hm1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hN_ne
    have hfix : (h : G) * m * (h : G)⁻¹ = m := by
      simpa [ψH] using congrArg Subtype.val (DFunLike.congr_fun hh ⟨m, hmN⟩)
    by_contra hh1
    have hhC : (⟨(h : G), hHC h.2⟩ : C) ≠ 1 := fun h0 ↦
      hh1 (Subtype.ext (congrArg (fun u : C ↦ (u : G)) h0))
    have hfixK : (MulAut.conjNormal (H := K) (h : G) : MulAut K) ⟨m, hN_le_K hmN⟩ =
        ⟨m, hN_le_K hmN⟩ := Subtype.ext hfix
    have hm_eq := frobenius_conj_fixedPointFree hC ⟨(h : G), hHC h.2⟩ hhC ⟨m, hN_le_K hmN⟩ hfixK
    exact hm1 (Subtype.ext (congrArg (fun u : K ↦ (u : G)) hm_eq))
  let _ : CommGroup ↥N := hN_ea.commGroup
  let _ : Module (ZMod s) (Additive ↥N) := hN_ea.moduleZMod
  let autToEnd : MulAut ↥N →* Module.End (ZMod s) (Additive ↥N) :=
    { toFun := fun f ↦ f.toMonoidHom.toZModLinearMap s
      map_one' := LinearMap.ext fun _ ↦ by simp
      map_mul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp }
  have haut_inj : Function.Injective autToEnd := fun _ _ h ↦
    MulEquiv.ext fun m ↦ Additive.ofMul.injective (by
      simpa [autToEnd] using LinearMap.congr_fun h (Additive.ofMul m))
  let ρ : Representation (ZMod s) (Q ⋊[φ] X) (Additive ↥N) :=
    autToEnd.comp (ψH.comp liftQX)
  obtain ⟨v, hv0, hv_fix⟩ :=
    aschbacher_exists_nonzero_fixed_of_abelian hq hp hsq Q.isPGroup hX_card φ hφ_inj ρ
      (haut_inj.comp (hψH_inj.comp hlift_inj))
  obtain ⟨x₀, hx₀_ord, _⟩ := exists_generator_of_prime_card hp hX_card
  have hx₀_ne : x₀ ≠ 1 := fun h1 ↦ hp.ne_one (by rw [← hx₀_ord, h1, orderOf_one])
  have hx₀C : (⟨((x₀ : H) : G), hHC (x₀ : H).2⟩ : C) ≠ 1 := fun h0 ↦
    hx₀_ne (Subtype.ext (Subtype.ext (congrArg (fun u : C ↦ (u : G)) h0)))
  have hm_fix : ((x₀ : H) : G) * (Additive.toMul v).1 * ((x₀ : H) : G)⁻¹ = (Additive.toMul v).1 :=
    congrArg Subtype.val (by
      simpa [ρ, autToEnd, ψH, liftQX] using congrArg Additive.toMul (hv_fix x₀))
  have hm_fixK : (MulAut.conjNormal (H := K) ((x₀ : H) : G) : MulAut K)
      ⟨(Additive.toMul v).1, hN_le_K (Additive.toMul v).2⟩ =
      ⟨(Additive.toMul v).1, hN_le_K (Additive.toMul v).2⟩ := Subtype.ext hm_fix
  have hm1 := frobenius_conj_fixedPointFree hC ⟨((x₀ : H) : G), hHC (x₀ : H).2⟩ hx₀C
    ⟨(Additive.toMul v).1, hN_le_K (Additive.toMul v).2⟩ hm_fixK
  have hvm1 : Additive.toMul v = 1 := Subtype.ext (congrArg (fun u : K ↦ (u : G)) hm1)
  exact hv0 (Additive.toMul.injective (hvm1.trans toMul_zero.symm))

/-- Every subgroup of order `p * q` (`p, q` primes) of a Frobenius complement of a finite soluble
Frobenius group is cyclic. -/
theorem frobenius_subgroup_card_prime_mul_prime_isCyclic {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {C H : Subgroup G} (hC : TauCeti.IsFrobeniusComplement C)
    (hHC : H ≤ C) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hcard : Nat.card H = p * q) :
    IsCyclic H := by
  classical
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · exact frobenius_subgroup_card_prime_mul_prime_isCyclic_lt hC hHC hp hq hpq hcard
  · have : Fact p.Prime := ⟨hp⟩
    by_cases hp2 : p = 2
    · subst hp2
      by_contra hnc
      have hcardH : Nat.card H = 4 := by simpa using hcard
      have hH_dvd_C : Nat.card H ∣ Nat.card C := by
        rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHC).toEquiv]
        exact Subgroup.card_subgroup_dvd_card (H.subgroupOf C)
      have heven : Even (Nat.card C) := even_iff_two_dvd.mpr ((by decide : 2 ∣ 4).trans
        (hcardH ▸ hH_dvd_C))
      obtain ⟨_, _, ht_uniq⟩ := frobenius_complement_existsUnique_involution_of_even hC heven
      have hall_two : ∀ x : H, x ≠ 1 → orderOf x = 2 := fun x hx1 ↦ by
        have hdvd : orderOf x ∣ 4 := hcardH ▸ orderOf_dvd_natCard x
        have hne1 : orderOf x ≠ 1 := mt orderOf_eq_one_iff.mp hx1
        have hne4 : orderOf x ≠ 4 := fun h4 ↦
          hnc (isCyclic_of_orderOf_eq_card x (h4.trans hcardH.symm))
        have hle : orderOf x ≤ 4 := Nat.le_of_dvd (by decide) hdvd
        interval_cases h : orderOf x <;> simp_all
      have : Fintype H := Fintype.ofFinite H
      have hfilt : (Finset.univ.erase (1 : H)).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
          ← Nat.card_eq_fintype_card, hcardH]
      have h1lt : 1 < (Finset.univ.erase (1 : H)).card := by omega
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp h1lt
      have hx_ord : orderOf (⟨(x : G), hHC x.2⟩ : C) = 2 := by
        rw [← Subgroup.orderOf_coe (⟨(x : G), hHC x.2⟩ : C), Subgroup.orderOf_coe x]
        exact hall_two x (Finset.ne_of_mem_erase hx)
      have hy_ord : orderOf (⟨(y : G), hHC y.2⟩ : C) = 2 := by
        rw [← Subgroup.orderOf_coe (⟨(y : G), hHC y.2⟩ : C), Subgroup.orderOf_coe y]
        exact hall_two y (Finset.ne_of_mem_erase hy)
      exact hxy (Subtype.ext (congrArg (fun u : C ↦ (u : G))
        ((ht_uniq _ hx_ord).trans (ht_uniq _ hy_ord).symm)))
    · let H' : Subgroup C := H.subgroupOf C
      have hH'_pgrp : IsPGroup p H' := IsPGroup.of_card <| by
        rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hHC).toEquiv, hcard, sq]
      obtain ⟨P, hH'_le_P⟩ := hH'_pgrp.exists_le_sylow
      have : IsCyclic P := frobenius_sylow_of_odd_isCyclic hC hp2 P
      have : IsCyclic (H'.subgroupOf (P : Subgroup C)) := Subgroup.isCyclic _
      have : IsCyclic H' :=
        isCyclic_of_surjective _ (Subgroup.subgroupOfEquivOfLe hH'_le_P).surjective
      exact isCyclic_of_surjective _ (Subgroup.subgroupOfEquivOfLe hHC).surjective
  · exact frobenius_subgroup_card_prime_mul_prime_isCyclic_lt hC hHC hq hp hqp
      (hcard.trans (mul_comm p q))

/-- Bundled classical structural properties of a finite soluble Frobenius group. -/
theorem frobenius_properties {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {C : Subgroup G} (hC : TauCeti.IsFrobeniusComplement C) :
    let K := TauCeti.frobeniusKernelSubgroup hC.isTISubgroup
    let _ : K.Normal := TauCeti.frobeniusKernelSubgroup_normal hC.isTISubgroup
    (∀ c : C, c ≠ 1 → MonoidHom.FixedPointFree (MulAut.conjNormal (c : G) : MulAut K)) ∧
    (Nat.card C ∣ Nat.card K - 1) ∧
    (Group.IsNilpotent K ∧ (Even (Nat.card C) → IsMulCommutative K)) ∧
    ((∀ {p : ℕ} [Fact p.Prime], p ≠ 2 → ∀ P : Sylow p C, IsCyclic P) ∧
      (∀ P : Sylow 2 C, IsCyclic P ∨ ∃ k : ℕ, 1 ≤ k ∧ Nonempty (P ≃* QuaternionGroup (2 ^ k)))) ∧
    (∀ {H : Subgroup G} (_ : H ≤ C) {p q : ℕ}, p.Prime → q.Prime → Nat.card H = p * q →
      IsCyclic H) ∧
    ((Odd (Nat.card C) → Group.IsMetacyclic C) ∧
      (Even (Nat.card C) →
        (∃! t : C, orderOf t = 2) ∧ ∀ t : C, orderOf t = 2 → t ∈ Subgroup.center C)) := by
  intro K _
  exact ⟨frobenius_conj_fixedPointFree hC,
    frobenius_card_dvd_kernel_sub_one hC,
    ⟨frobenius_kernel_isNilpotent hC, frobenius_kernel_isMulCommutative_of_even hC⟩,
    ⟨fun hp P ↦ frobenius_sylow_of_odd_isCyclic hC hp P,
     fun P ↦ frobenius_sylow_two_isCyclic_or_quaternion hC P⟩,
    fun {_} hHC {_ _} hp hq hcard ↦
      frobenius_subgroup_card_prime_mul_prime_isCyclic hC hHC hp hq hcard,
    ⟨frobenius_complement_isMetacyclic_of_odd hC,
     frobenius_complement_existsUnique_involution_mem_center_of_even hC⟩⟩

/-! ### 2. Normality of Prime-Order Subgroups in Odd-Order Soluble Frobenius Complements -/

/-- In a soluble Frobenius complement `C` of odd order, every subgroup `⟨s⟩` of prime order is
normal in `C`. -/
theorem normal_zpowers_of_prime_order_of_odd_frobeniusComplement {G : Type*} [Group G]
    [Finite G] [Group.IsSolvable G] {C : Subgroup G} (hC : TauCeti.IsFrobeniusComplement C)
    (hodd : Odd (Nat.card C)) {s : C} (hs : (orderOf s).Prime) :
    (Subgroup.zpowers s).Normal := by
  set t := orderOf s with ht_def
  have ht : t.Prime := hs
  have : Fact t.Prime := ⟨ht⟩
  have ht_dvd : t ∣ Nat.card C := ht_def ▸ orderOf_dvd_natCard s
  have ht2 : t ≠ 2 := fun h2 ↦ Nat.not_even_iff_odd.mpr hodd (even_iff_two_dvd.mpr (h2 ▸ ht_dvd))
  by_contra hnot
  by_cases hsF : s ∈ Subgroup.fittingSubgroup C
  · let F := Subgroup.fittingSubgroup C
    have hz_pgrp : IsPGroup t (Subgroup.zpowers (⟨s, hsF⟩ : F)) := IsPGroup.of_card <| by
      rw [Nat.card_zpowers, pow_one]
      exact (Subgroup.orderOf_coe (⟨s, hsF⟩ : F)).symm.trans ht_def.symm
    obtain ⟨P, hP_le⟩ := hz_pgrp.exists_le_sylow
    have hP_char : (P : Subgroup F).Characteristic := Sylow.characteristic_of_normal P inferInstance
    let P_C : Subgroup C := (P : Subgroup F).map F.subtype
    have hPC_norm : P_C.Normal := ⟨fun x hx g ↦ by
      rcases Subgroup.mem_map.mp hx with ⟨a, ha, rfl⟩
      have hmap := Subgroup.characteristic_iff_map_eq.mp hP_char (MulAut.conjNormal (H := F) g)
      have hmem : MulAut.conjNormal (H := F) g a ∈ (P : Subgroup F) := by
        rw [← hmap]; exact Subgroup.mem_map_of_mem (MulAut.conjNormal (H := F) g).toMonoidHom ha
      exact Subgroup.mem_map_of_mem F.subtype hmem⟩
    have hs_Ot : s ∈ Subgroup.pCore t C :=
      (Subgroup.le_pCore_of_normal_of_isPGroup (P.isPGroup.map F.subtype))
        (Subgroup.mem_map_of_mem F.subtype (hP_le (Subgroup.mem_zpowers _)))
    let Ot := Subgroup.pCore t C
    obtain ⟨Pt, hOt_le_Pt⟩ := (Subgroup.isPGroup_pCore t C).exists_le_sylow
    have : IsCyclic Pt := frobenius_sylow_of_odd_isCyclic hC ht2 Pt
    have : IsCyclic Ot :=
      isCyclic_of_surjective _ (Subgroup.subgroupOfEquivOfLe hOt_le_Pt).surjective
    let Ω := Ot.ohm t 1
    have hz_le_Ω : Subgroup.zpowers s ≤ Ω :=
      Subgroup.zpowers_le.mpr
        (Subgroup.mem_ohm_of_pow_eq_one hs_Ot (by rw [pow_one, ht_def, pow_orderOf_eq_one]))
    have : IsCyclic Ω :=
      isCyclic_of_surjective _ (Subgroup.subgroupOfEquivOfLe Subgroup.ohm_le_self).surjective
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Ω)
    have hg_pow : g ^ t = 1 :=
      Subtype.ext (ohm_one_pow_eq_one_of_isMulCommutative inferInstance t g.2)
    have hΩ_card_le : Nat.card Ω ≤ t := by
      rw [← orderOf_eq_card_of_forall_mem_zpowers hg]
      exact Nat.le_of_dvd ht.pos (orderOf_dvd_of_pow_eq_one hg_pow)
    have hz_eq_Ω : Subgroup.zpowers s = Ω :=
      Subgroup.eq_of_le_of_card_ge hz_le_Ω (by rw [Nat.card_zpowers, ← ht_def]; exact hΩ_card_le)
    exact hnot (hz_eq_Ω ▸ Subgroup.ohm_normal)
  · have hcent_le := Subgroup.centralizer_fittingSubgroup_le_of_isSolvable (G := C)
    have hex_r : ∃ r ∈ (Nat.card C).primeFactors,
        ¬ ∀ x ∈ Subgroup.pCore r C, Commute s x := by
      by_contra hall
      push Not at hall
      apply hsF
      apply hcent_le
      rw [Subgroup.mem_centralizer_iff]
      intro f hf
      have hle : Subgroup.fittingSubgroup C ≤ Subgroup.centralizer ({s} : Set C) := by
        rw [Subgroup.fittingSubgroup_eq_iSup_pCore]
        refine iSup₂_le fun r hr x hx ↦ Subgroup.mem_centralizer_iff.mpr fun u hu ↦ ?_
        rw [Set.mem_singleton_iff.mp hu]; exact (hall r hr x hx).eq
      exact (Subgroup.mem_centralizer_iff.mp (hle hf) s (Set.mem_singleton s)).symm
    obtain ⟨r, hr_mem, hr_not_comm⟩ := hex_r
    have hr : r.Prime := Nat.prime_of_mem_primeFactors hr_mem
    have : Fact r.Prime := ⟨hr⟩
    have hr2 : r ≠ 2 := fun h2 ↦ Nat.not_even_iff_odd.mpr hodd
      (even_iff_two_dvd.mpr (h2 ▸ Nat.dvd_of_mem_primeFactors hr_mem))
    let R := Subgroup.pCore r C
    have hR_pgrp : IsPGroup r R := Subgroup.isPGroup_pCore r C
    obtain ⟨Pr, hR_le_Pr⟩ := hR_pgrp.exists_le_sylow
    have : IsCyclic Pr := frobenius_sylow_of_odd_isCyclic hC hr2 Pr
    have : IsCyclic R :=
      isCyclic_of_surjective _ (Subgroup.subgroupOfEquivOfLe hR_le_Pr).surjective
    have hrt : r ≠ t := fun hrt_eq ↦ by
      have hz_pgrp : IsPGroup r (Subgroup.zpowers s) :=
        IsPGroup.of_card (by rw [Nat.card_zpowers, ← ht_def, ← hrt_eq, pow_one])
      obtain ⟨P, hP_le⟩ := hz_pgrp.exists_le_sylow
      have hR_le_P : R ≤ P := by
        dsimp only [R]; rw [Subgroup.pCore_eq_iInf_sylow]; exact iInf_le _ P
      have : IsCyclic P := frobenius_sylow_of_odd_isCyclic hC hr2 P
      have hP_comm : IsMulCommutative P := inferInstance
      exact hr_not_comm fun x hx ↦
        congrArg Subtype.val (hP_comm.1.1 ⟨s, hP_le (Subgroup.mem_zpowers s)⟩ ⟨x, hR_le_P hx⟩)
    let Ω := R.ohm r 1
    have hΩ_ne : Ω ≠ ⊥ := fun hbot ↦ hr_not_comm fun x hx ↦ by
      have hx1 : x = 1 := by
        by_contra hx_ne
        obtain ⟨y, hy_ord, hy_zpow⟩ := exists_prime_order_mem_zpowers ⟨x, hx_ne⟩
        have hyR : y.1 ∈ R := (Subgroup.zpowers_le.mpr hx) hy_zpow
        obtain ⟨k, hk⟩ := hR_pgrp ⟨y.1, hyR⟩
        have hy_ord_r : orderOf y.1 = r := (Nat.prime_dvd_prime_iff_eq hy_ord hr).mp
          (hy_ord.dvd_of_dvd_pow (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hk)))
        have hy_pow : y.1 ^ (r ^ 1) = 1 := by rw [pow_one, ← hy_ord_r, pow_orderOf_eq_one]
        exact y.2 (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_ohm_of_pow_eq_one hyR hy_pow))
      rw [hx1]; exact Commute.one_right s
    have : IsCyclic Ω :=
      isCyclic_of_surjective _ (Subgroup.subgroupOfEquivOfLe Subgroup.ohm_le_self).surjective
    have hΩ_card : Nat.card Ω = r := by
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Ω)
      have hg_ne : g ≠ 1 := fun h1 ↦ by
        obtain ⟨w, hw⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hΩ_ne
        obtain ⟨k, hk⟩ := hg w
        change g ^ k = w at hk; rw [h1, one_zpow] at hk; exact hw hk.symm
      have hg_pow : g ^ r = 1 :=
        Subtype.ext (ohm_one_pow_eq_one_of_isMulCommutative inferInstance r g.2)
      rw [← orderOf_eq_card_of_forall_mem_zpowers hg, orderOf_eq_prime hg_pow hg_ne]
    have hΩ_norm : Ω.Normal := Subgroup.ohm_normal
    let H_C : Subgroup C := Ω ⊔ Subgroup.zpowers s
    have hinf_bot : Ω ⊓ Subgroup.zpowers s = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
      rw [Subgroup.mem_bot]
      have hd₁ : orderOf x ∣ r := by
        have h : orderOf x = orderOf (⟨x, hx.1⟩ : Ω) := Subgroup.orderOf_coe ⟨x, hx.1⟩
        rw [h, ← hΩ_card]; exact orderOf_dvd_natCard _
      have hd₂ : orderOf x ∣ t := by
        have h : orderOf x = orderOf (⟨x, hx.2⟩ : Subgroup.zpowers s) :=
          Subgroup.orderOf_coe ⟨x, hx.2⟩
        rw [h, ht_def, ← Nat.card_zpowers s]; exact orderOf_dvd_natCard _
      exact orderOf_eq_one_iff.mp (Nat.dvd_one.mp
        (((Nat.coprime_primes hr ht).mpr hrt).gcd_eq_one ▸ Nat.dvd_gcd hd₁ hd₂))
    have hHC_card : Nat.card H_C = r * t := by
      have hperm : ArePermutable Ω (Subgroup.zpowers s) :=
        ArePermutable.of_le_normalizer_right (by
          rw [Subgroup.normalizer_eq_top_iff.mpr hΩ_norm]; exact le_top)
      let μ : Ω × Subgroup.zpowers s → H_C := fun ab ↦
        ⟨ab.1.1 * ab.2.1, H_C.mul_mem ((le_sup_left : Ω ≤ H_C) ab.1.2)
          ((le_sup_right : Subgroup.zpowers s ≤ H_C) ab.2.2)⟩
      have hμ_inj : Function.Injective μ := fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h ↦ by
        have heq : a₁.1 * b₁.1 = a₂.1 * b₂.1 := congrArg Subtype.val h
        have hmem : a₂.1⁻¹ * a₁.1 ∈ Ω ⊓ Subgroup.zpowers s :=
          ⟨Ω.mul_mem (Ω.inv_mem a₂.2) a₁.2, by
            have : a₂.1⁻¹ * a₁.1 = b₂.1 * b₁.1⁻¹ := by
              calc a₂.1⁻¹ * a₁.1 = a₂.1⁻¹ * (a₁.1 * b₁.1) * b₁.1⁻¹ := by group
                _ = a₂.1⁻¹ * (a₂.1 * b₂.1) * b₁.1⁻¹ := by rw [heq]
                _ = b₂.1 * b₁.1⁻¹ := by group
            exact this ▸ (Subgroup.zpowers s).mul_mem b₂.2 ((Subgroup.zpowers s).inv_mem b₁.2)⟩
        have ha : a₁ = a₂ :=
          Subtype.ext (eq_of_inv_mul_eq_one (Subgroup.mem_bot.mp (hinf_bot ▸ hmem))).symm
        exact Prod.ext ha (Subtype.ext (mul_left_cancel (congrArg Subtype.val ha ▸ heq)))
      have hμ_surj : Function.Surjective μ := fun ⟨x, hx⟩ ↦ by
        have hx' : x ∈ (Ω : Set C) * (Subgroup.zpowers s : Set C) := by
          rw [← ArePermutable.coe_sup_eq_mul hperm]; exact hx
        rcases Set.mem_mul.mp hx' with ⟨a, ha, b, hb, hab⟩
        exact ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, Subtype.ext hab⟩
      rw [← Nat.card_congr (Equiv.ofBijective μ ⟨hμ_inj, hμ_surj⟩), Nat.card_prod,
        hΩ_card, Nat.card_zpowers, ← ht_def]
    let H : Subgroup G := H_C.map C.subtype
    have hH_card : Nat.card H = r * t := by
      rw [← Nat.card_congr (Subgroup.equivMapOfInjective H_C C.subtype C.subtype_injective).toEquiv,
        hHC_card]
    have : IsCyclic H := frobenius_subgroup_card_prime_mul_prime_isCyclic hC
      (by rintro _ ⟨x, _, rfl⟩; exact x.2) hr ht hH_card
    have : IsCyclic H_C := isCyclic_of_surjective _
      (Subgroup.equivMapOfInjective H_C C.subtype C.subtype_injective).symm.surjective
    have hHC_comm : IsMulCommutative H_C := inferInstance
    have hfix : ∀ x ∈ Ω, Commute s x := fun x hx ↦
      congrArg Subtype.val (hHC_comm.1.1 ⟨s, (le_sup_right : Subgroup.zpowers s ≤ H_C)
        (Subgroup.mem_zpowers s)⟩ ⟨x, (le_sup_left : Ω ≤ H_C) hx⟩)
    have hR_norm : R.Normal := Subgroup.instNormalPCore r
    have hs_norm_R : s ∈ Subgroup.normalizer (R : Set C) :=
      (Subgroup.normalizer_eq_top_iff.mpr hR_norm) ▸ Subgroup.mem_top s
    exact hr_not_comm (le_centralizer_of_le_centralizer_ohm_one_of_isCyclic hr hR_pgrp hs_norm_R
      (ht_def ▸ (Nat.coprime_primes ht hr).mpr hrt.symm) hfix)

/-! ### 3. Connected Components of Disconnected Frobenius Normalising Graphs -/

private def normalisingGraphSubgroupIso {G : Type*} [Group G] (H : Subgroup G) :
    normalisingGraph H ≃g (normalisingGraph G).induce (subgroupVerts H) where
  toEquiv :=
    { toFun := fun x ↦ ⟨⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩, x.1.2⟩
      invFun := fun x ↦ ⟨⟨x.1.1, x.2⟩, fun h ↦ x.1.2 (congrArg Subtype.val h)⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  map_rel_iff' := fun {x y} ↦ by
    simp only [SimpleGraph.induce_adj, normalisingGraph_adj, Equiv.coe_fn_mk]
    have hne_iff : (⟨x.1.1, fun h ↦ x.2 (Subtype.ext h)⟩ : NonTrivialElem G) ≠
        ⟨y.1.1, fun h ↦ y.2 (Subtype.ext h)⟩ ↔ x ≠ y :=
      ⟨fun h hxy ↦ h (by subst hxy; rfl),
       fun h hxy ↦ h (Subtype.ext (Subtype.ext (congrArg (fun u : NonTrivialElem G ↦ u.1) hxy)))⟩
    have hnorm_iff : ∀ a b : H,
        Subgroup.zpowers (a : G) ≤ Subgroup.normalizer (Subgroup.zpowers (b : G) : Set G) ↔
        Subgroup.zpowers a ≤ Subgroup.normalizer (Subgroup.zpowers b : Set H) := fun a b ↦ by
      rw [Subgroup.zpowers_le, Subgroup.zpowers_le, Subgroup.mem_normalizer_iff,
        Subgroup.mem_normalizer_iff]
      refine ⟨fun h u ↦ ?_, fun h g ↦ ?_⟩
      · have hu := h (u : G)
        simp only [Subgroup.mem_zpowers_iff] at hu ⊢
        exact ⟨fun ⟨k, hk⟩ ↦ let ⟨m, hm⟩ := hu.mp ⟨k, congrArg Subtype.val hk⟩; ⟨m, Subtype.ext hm⟩,
          fun ⟨k, hk⟩ ↦ let ⟨m, hm⟩ := hu.mpr ⟨k, congrArg Subtype.val hk⟩; ⟨m, Subtype.ext hm⟩⟩
      · simp only [Subgroup.mem_zpowers_iff]
        refine ⟨fun ⟨k, hk⟩ ↦ hk ▸ ?_, fun ⟨k, hk⟩ ↦ ?_⟩
        · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp ((h (b ^ k)).mp ⟨k, rfl⟩)
          exact ⟨m, congrArg Subtype.val hm⟩
        · have hgH : g ∈ H := by
            have hconjH : (a : G) * g * (a : G)⁻¹ ∈ H := hk ▸ H.zpow_mem b.2 k
            have : g = (a : G)⁻¹ * ((a : G) * g * (a : G)⁻¹) * (a : G) := by group
            exact this ▸ H.mul_mem (H.mul_mem (H.inv_mem a.2) hconjH) a.2
          obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp ((h ⟨g, hgH⟩).mpr ⟨k, Subtype.ext hk⟩)
          exact ⟨m, congrArg Subtype.val hm⟩
    rw [hne_iff, hnorm_iff y.1 x.1, hnorm_iff x.1 y.1]

private theorem frobenius_vertex_mem_kernel_or_conj {G : Type*} [Group G] [Finite G]
    {C : Subgroup G} (hC : TauCeti.IsFrobeniusComplement C) (x : NonTrivialElem G) :
    x ∈ subgroupVerts (TauCeti.frobeniusKernelSubgroup hC.isTISubgroup) ∨
      ∃ k : TauCeti.frobeniusKernelSubgroup hC.isTISubgroup,
        x ∈ subgroupVerts (MulAut.conj (k : G) • C) := by
  by_cases hxK : x.1 ∈ TauCeti.frobeniusKernelSubgroup hC.isTISubgroup
  · exact Or.inl hxK
  · right
    have hx_not : x.1 ∉ TauCeti.frobeniusKernel C := by
      rwa [← TauCeti.coe_frobeniusKernelSubgroup hC.isTISubgroup]
    obtain ⟨_, g, hg⟩ := TauCeti.notMem_frobeniusKernel_iff.mp hx_not
    have hcompl := TauCeti.frobeniusKernel_isComplement' hC.isTISubgroup
    obtain ⟨k, hk, c, hc, rfl⟩ :=
      Set.mem_mul.mp (Set.eq_univ_iff_forall.mp (Subgroup.isComplement'_def.mp hcompl).mul_eq g)
    rw [SetLike.mem_coe] at hk hc
    refine ⟨⟨k, hk⟩, ?_⟩
    rw [mem_subgroupVerts, mem_conj_smul_iff]
    have h1 : k⁻¹ * x.1 * k = c * ((k * c)⁻¹ * x.1 * (k * c)) * c⁻¹ := by group
    exact h1 ▸ C.mul_mem (C.mul_mem hc hg) (C.inv_mem hc)

private theorem frobenius_complement_exists_normal_isCyclic {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {C : Subgroup G} (hC : TauCeti.IsFrobeniusComplement C) :
    ∃ N : Subgroup C, N.Normal ∧ IsCyclic N ∧ N ≠ ⊥ := by
  rcases Nat.even_or_odd (Nat.card C) with heven | hodd
  · obtain ⟨⟨t, ht_ord, _⟩, hcenter⟩ :=
      frobenius_complement_existsUnique_involution_mem_center_of_even hC heven
    have ht_center := hcenter t ht_ord
    have ht_ne : t ≠ 1 := fun h1 ↦ by rw [h1, orderOf_one] at ht_ord; omega
    refine ⟨Subgroup.zpowers t, ⟨fun x hx c ↦ ?_⟩, inferInstance, fun hbot ↦
      ht_ne (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers t))⟩
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
    have hcomm : Commute c t := Subgroup.mem_center_iff.mp ht_center c
    rw [(hcomm.zpow_right k).eq, show t ^ k * c * c⁻¹ = t ^ k by group]
    exact Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩
  · obtain ⟨x, hx1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hC.ne_bot
    obtain ⟨s, hs_ord, _⟩ := exists_prime_order_mem_zpowers (G := C) ⟨x, hx1⟩
    exact ⟨Subgroup.zpowers s.1,
      normal_zpowers_of_prime_order_of_odd_frobeniusComplement hC hodd hs_ord, inferInstance,
      fun hbot ↦ s.2 (Subgroup.mem_bot.mp (hbot ▸ Subgroup.mem_zpowers s.1))⟩

private theorem connected_and_diam_le_two_of_iso {V W : Type*} [Finite V] [Nonempty V]
    {Γ : SimpleGraph V} {Δ : SimpleGraph W} (e : Γ ≃g Δ)
    (hconn : Γ.Connected) (hdiam : Γ.diam ≤ 2) : Δ.Connected ∧ Δ.diam ≤ 2 := by
  have hne : Γ.ediam ≠ ⊤ := (SimpleGraph.connected_iff_ediam_ne_top (G := Γ)).mp hconn
  have hediam : Δ.ediam ≤ 2 := SimpleGraph.ediam_le_of_edist_le fun u v ↦ by
    rw [← e.apply_symm_apply u, ← e.apply_symm_apply v, e.edist_eq]
    calc Γ.edist (e.symm u) (e.symm v) ≤ Γ.ediam := SimpleGraph.edist_le_ediam
      _ = (Γ.diam : ℕ∞) := (ENat.natCast_toNat hne).symm
      _ ≤ 2 := by exact_mod_cast hdiam
  have : Nonempty W := ⟨e (Classical.arbitrary V)⟩
  exact ⟨SimpleGraph.connected_of_ediam_ne_top (ne_top_of_le_ne_top (by decide) hediam),
    ENat.toNat_le_of_le_natCast hediam⟩

private theorem frobenius_induce_kernel_connected_and_diam_le_two {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {C : Subgroup G} (hC : TauCeti.IsFrobeniusComplement C) :
    let K := TauCeti.frobeniusKernelSubgroup hC.isTISubgroup
    ((normalisingGraph G).induce (subgroupVerts K)).Connected ∧
      ((normalisingGraph G).induce (subgroupVerts K)).diam ≤ 2 := by
  let K := TauCeti.frobeniusKernelSubgroup hC.isTISubgroup
  have : Nontrivial K :=
    nontrivial_of_ne_bot (TauCeti.frobeniusKernelSubgroup_ne_bot hC.isTISubgroup hC.ne_top)
  have : Group.IsNilpotent K := frobenius_kernel_isNilpotent hC
  obtain ⟨hconn, hdiam⟩ := normalisingGraph_diam_le_two_of_isNilpotent (G := K)
  exact connected_and_diam_le_two_of_iso (normalisingGraphSubgroupIso K) hconn hdiam

private theorem frobenius_induce_conj_connected_and_diam_le_two {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {C : Subgroup G} (hC : TauCeti.IsFrobeniusComplement C) (g : G) :
    ((normalisingGraph G).induce (subgroupVerts (MulAut.conj g • C))).Connected ∧
      ((normalisingGraph G).induce (subgroupVerts (MulAut.conj g • C))).diam ≤ 2 := by
  have : Nontrivial C := nontrivial_of_ne_bot hC.ne_bot
  obtain ⟨hconnC, hdiamC⟩ := normalisingGraph_diam_le_two_of_exists_normal_isCyclic (G := C)
    (frobenius_complement_exists_normal_isCyclic hC)
  let isoG := normalisingGraphConjIso g
  let e₂ : (normalisingGraph G).induce (subgroupVerts C) ≃g
      (normalisingGraph G).induce (subgroupVerts (MulAut.conj g • C)) :=
    { toEquiv :=
        { toFun := fun x ↦ ⟨isoG x.1, mem_conj_smul_conjIso g x.2⟩
          invFun := fun x ↦ ⟨isoG.symm x.1, (mem_conj_smul_iff g C x.1.1).mp x.2⟩
          left_inv := fun x ↦ Subtype.ext (isoG.symm_apply_apply x.1)
          right_inv := fun x ↦ Subtype.ext (isoG.apply_symm_apply x.1) }
      map_rel_iff' := fun {_ _} ↦ by
        simp only [SimpleGraph.induce_adj, Equiv.coe_fn_mk]; exact isoG.map_rel_iff }
  exact connected_and_diam_le_two_of_iso ((normalisingGraphSubgroupIso C).trans e₂) hconnC hdiamC

/-- In the normalising graph of a Frobenius group, there are no edges between elements of distinct
Frobenius complements. -/
theorem frobenius_not_adj_distinct_conjugates {G : Type*} [Group G] [Finite G]
    {C : Subgroup G} (hC : TauCeti.IsFrobeniusComplement C)
    {k₁ k₂ : TauCeti.frobeniusKernelSubgroup hC.isTISubgroup} (hne : k₁ ≠ k₂)
    {x y : NonTrivialElem G}
    (hx : x ∈ subgroupVerts (MulAut.conj (k₁ : G) • C))
    (hy : y ∈ subgroupVerts (MulAut.conj (k₂ : G) • C)) :
    ¬ (normalisingGraph G).Adj x y := by
  have haux : ∀ (g₁ g₂ : TauCeti.frobeniusKernelSubgroup hC.isTISubgroup), g₁ ≠ g₂ →
      ∀ (a b : NonTrivialElem G), a ∈ subgroupVerts (MulAut.conj (g₁ : G) • C) →
        b ∈ subgroupVerts (MulAut.conj (g₂ : G) • C) →
        Subgroup.zpowers a.1 ≤ Subgroup.normalizer (Subgroup.zpowers b.1 : Set G) → False := by
    intro g₁ g₂ hne' a b ha hb hnorm
    let a' : G := (g₂ : G)⁻¹ * a.1 * (g₂ : G)
    let b' : G := (g₂ : G)⁻¹ * b.1 * (g₂ : G)
    have hb'_mem : b' ∈ C := (mem_conj_smul_iff (g₂ : G) C b.1).mp hb
    have hb'_ne : b' ≠ 1 := fun h1 ↦ b.2 <| by
      calc b.1 = (g₂ : G) * b' * (g₂ : G)⁻¹ := by dsimp [b']; group
        _ = 1 := by rw [h1]; group
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp
      (((Subgroup.mem_normalizer_iff.mp (Subgroup.zpowers_le.mp hnorm)) b.1).mp
        (Subgroup.mem_zpowers b.1))
    have hconj_b' : a' * b' * a'⁻¹ ∈ C := by
      have heq : a' * b' * a'⁻¹ = b' ^ m := by
        calc a' * b' * a'⁻¹ = (g₂ : G)⁻¹ * (a.1 * b.1 * a.1⁻¹) * (g₂ : G) := by
              dsimp [a', b']; group
          _ = (g₂ : G)⁻¹ * b.1 ^ m * (g₂ : G) := by rw [← hm]
          _ = b' ^ m := by
              simpa [b', MulAut.conj_apply] using map_zpow (MulAut.conj (g₂ : G)⁻¹) b.1 m
      exact heq ▸ C.zpow_mem hb'_mem m
    have ha'_mem : a' ∈ C :=
      by_contra fun ha'_not ↦ hb'_ne (hC.isTISubgroup.eq_one ha'_not hb'_mem hconj_b')
    have ha'_ne : a' ≠ 1 := fun h1 ↦ a.2 <| by
      calc a.1 = (g₂ : G) * a' * (g₂ : G)⁻¹ := by dsimp [a']; group
        _ = 1 := by rw [h1]; group
    let d : TauCeti.frobeniusKernelSubgroup hC.isTISubgroup := g₁⁻¹ * g₂
    have hd_notC : (d : G) ∉ C := fun hdC ↦ hne' <| eq_of_inv_mul_eq_one <| Subtype.ext <|
      Subgroup.disjoint_def.mp (TauCeti.frobeniusKernel_isComplement' hC.isTISubgroup).disjoint
        d.2 hdC
    have hconj_a' : (d : G) * a' * (d : G)⁻¹ ∈ C := by
      have heq : (d : G) * a' * (d : G)⁻¹ = (g₁ : G)⁻¹ * a.1 * (g₁ : G) := by
        change ((g₁⁻¹ * g₂ : TauCeti.frobeniusKernelSubgroup hC.isTISubgroup) : G) *
          ((g₂ : G)⁻¹ * a.1 * (g₂ : G)) *
          ((g₁⁻¹ * g₂ : TauCeti.frobeniusKernelSubgroup hC.isTISubgroup) : G)⁻¹ =
          (g₁ : G)⁻¹ * a.1 * (g₁ : G)
        push_cast; group
      exact heq ▸ (mem_conj_smul_iff (g₁ : G) C a.1).mp ha
    exact ha'_ne (hC.isTISubgroup.eq_one hd_notC ha'_mem hconj_a')
  intro hadj
  rcases hadj.2 with hy_norm | hx_norm
  · exact haux k₂ k₁ hne.symm y x hy hx hy_norm
  · exact haux k₁ k₂ hne x y hx hy hx_norm

private theorem frobenius_preconnected_iff_exists_adj_complement_kernel {G : Type*} [Group G]
    [Finite G] [Group.IsSolvable G] {C : Subgroup G} (hC : TauCeti.IsFrobeniusComplement C) :
    (normalisingGraph G).Preconnected ↔
      ∃ c ∈ subgroupVerts C,
        ∃ k ∈ subgroupVerts (TauCeti.frobeniusKernelSubgroup hC.isTISubgroup),
          (normalisingGraph G).Adj c k := by
  let K := TauCeti.frobeniusKernelSubgroup hC.isTISubgroup
  have hK_norm : K.Normal := TauCeti.frobeniusKernelSubgroup_normal hC.isTISubgroup
  have hK_conn := (frobenius_induce_kernel_connected_and_diam_le_two hC).1
  have hC_conn : ∀ g : G,
      ((normalisingGraph G).induce (subgroupVerts (MulAut.conj g • C))).Connected :=
    fun g ↦ (frobenius_induce_conj_connected_and_diam_le_two hC g).1
  have hreach_sub : ∀ (S : Set (NonTrivialElem G)),
      ((normalisingGraph G).induce S).Connected →
      ∀ u ∈ S, ∀ v ∈ S, (normalisingGraph G).Reachable u v := fun S hS u hu v hv ↦
    let ⟨w⟩ := hS ⟨u, hu⟩ ⟨v, hv⟩; ⟨w.map (SimpleGraph.Embedding.induce S).toHom⟩
  constructor
  · intro hconn
    by_contra hno; push Not at hno
    have hclosedK : ∀ u v : NonTrivialElem G,
        u ∈ subgroupVerts K → (normalisingGraph G).Adj u v → v ∈ subgroupVerts K := by
      intro u v hu hadj
      rcases frobenius_vertex_mem_kernel_or_conj hC v with hvK | ⟨k, hvk⟩
      · exact hvK
      · let iso := normalisingGraphConjIso (k : G)⁻¹
        exact (hno (iso v) (mem_of_conjIso_inv_conj_smul (k : G) hvk) (iso u)
          (hK_norm.conj_mem u.1 hu (k : G)⁻¹) (iso.map_rel_iff.mpr hadj.symm)).elim
    obtain ⟨k₀, hk₀⟩ := subgroupVerts_nonempty
      (TauCeti.frobeniusKernelSubgroup_ne_bot hC.isTISubgroup hC.ne_top)
    obtain ⟨c₀, hc₀⟩ := subgroupVerts_nonempty hC.ne_bot
    obtain ⟨w⟩ := hconn k₀ c₀
    exact c₀.2 (Subgroup.disjoint_def.mp
      (TauCeti.frobeniusKernel_isComplement' hC.isTISubgroup).disjoint
      (mem_of_walk_closed hclosedK w hk₀) hc₀)
  · rintro ⟨c₀, hc₀, k₀, hk₀, hadj₀⟩
    have hreach_k₀ : ∀ x : NonTrivialElem G, (normalisingGraph G).Reachable x k₀ := fun x ↦ by
      rcases frobenius_vertex_mem_kernel_or_conj hC x with hxK | ⟨g, hxg⟩
      · exact hreach_sub (subgroupVerts K) hK_conn x hxK k₀ hk₀
      · let iso := normalisingGraphConjIso (g : G)
        have h1 := hreach_sub _ (hC_conn (g : G)) x hxg (iso c₀) (mem_conj_smul_conjIso (g : G) hc₀)
        exact h1.trans ((iso.map_rel_iff.mpr hadj₀).reachable.trans
          (hreach_sub _ hK_conn (iso k₀) (hK_norm.conj_mem k₀.1 hk₀ (g : G)) k₀ hk₀))
    exact fun x y ↦ (hreach_k₀ x).trans (hreach_k₀ y).symm

/-- If the normalising graph of a finite soluble Frobenius group `G = KC` is disconnected, then
its connected components are precisely `K#` and `(C^k)#` (`k ∈ K`), and every connected component
has induced diameter at most `2`. -/
theorem frobenius_connectedComponents_of_not_preconnected {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {C : Subgroup G} (hC : TauCeti.IsFrobeniusComplement C)
    (hdisc : ¬ (normalisingGraph G).Preconnected) :
    (∀ c : (normalisingGraph G).ConnectedComponent,
      c.supp = subgroupVerts (TauCeti.frobeniusKernelSubgroup hC.isTISubgroup) ∨
        ∃ k : TauCeti.frobeniusKernelSubgroup hC.isTISubgroup,
          c.supp = subgroupVerts (MulAut.conj (k : G) • C)) ∧
    (∃ c : (normalisingGraph G).ConnectedComponent,
      c.supp = subgroupVerts (TauCeti.frobeniusKernelSubgroup hC.isTISubgroup)) ∧
    (∀ k : TauCeti.frobeniusKernelSubgroup hC.isTISubgroup,
      ∃ c : (normalisingGraph G).ConnectedComponent,
        c.supp = subgroupVerts (MulAut.conj (k : G) • C)) ∧
    (∀ c : (normalisingGraph G).ConnectedComponent,
      ((normalisingGraph G).induce c.supp).diam ≤ 2) := by
  let K := TauCeti.frobeniusKernelSubgroup hC.isTISubgroup
  have hK_norm : K.Normal := TauCeti.frobeniusKernelSubgroup_normal hC.isTISubgroup
  have hno_CK : ∀ (k : K) (u : NonTrivialElem G),
      u ∈ subgroupVerts (MulAut.conj (k : G) • C) →
      ∀ v ∈ subgroupVerts K, ¬ (normalisingGraph G).Adj u v := fun k u hu v hv hadj ↦ by
    apply hdisc; rw [frobenius_preconnected_iff_exists_adj_complement_kernel hC]
    let iso := normalisingGraphConjIso (k : G)⁻¹
    exact ⟨iso u, mem_of_conjIso_inv_conj_smul (k : G) hu, iso v,
      hK_norm.conj_mem v.1 hv (k : G)⁻¹, iso.map_rel_iff.mpr hadj⟩
  have hsupp_eq : ∀ (S : Set (NonTrivialElem G)),
      ((normalisingGraph G).induce S).Connected →
      (∀ u v, u ∈ S → (normalisingGraph G).Adj u v → v ∈ S) →
      ∀ x ∈ S, ((normalisingGraph G).connectedComponentMk x).supp = S := fun S hS hclosed x hx ↦ by
    ext y
    simp only [SimpleGraph.ConnectedComponent.mem_supp_iff, SimpleGraph.ConnectedComponent.eq]
    exact ⟨fun ⟨w⟩ ↦ mem_of_walk_closed hclosed w.reverse hx,
      fun hy ↦ let ⟨w⟩ := hS ⟨y, hy⟩ ⟨x, hx⟩; ⟨w.map (SimpleGraph.Embedding.induce S).toHom⟩⟩
  have hclosedK : ∀ u v, u ∈ subgroupVerts K → (normalisingGraph G).Adj u v →
      v ∈ subgroupVerts K := fun u v hu hadj ↦
    (frobenius_vertex_mem_kernel_or_conj hC v).elim id
      fun ⟨k, hvk⟩ ↦ (hno_CK k v hvk u hu hadj.symm).elim
  have hclosedC : ∀ (k : K) u v, u ∈ subgroupVerts (MulAut.conj (k : G) • C) →
      (normalisingGraph G).Adj u v → v ∈ subgroupVerts (MulAut.conj (k : G) • C) :=
    fun k u v hu hadj ↦ by
      rcases frobenius_vertex_mem_kernel_or_conj hC v with hvK | ⟨k', hvk'⟩
      · exact (hno_CK k u hu v hvK hadj).elim
      · by_cases hkk' : k = k'
        · exact hkk' ▸ hvk'
        · exact (frobenius_not_adj_distinct_conjugates hC hkk' hu hvk' hadj).elim
  have hK_cd := frobenius_induce_kernel_connected_and_diam_le_two hC
  have hC_cd : ∀ k : K,
      ((normalisingGraph G).induce (subgroupVerts (MulAut.conj (k : G) • C))).Connected ∧
      ((normalisingGraph G).induce (subgroupVerts (MulAut.conj (k : G) • C))).diam ≤ 2 :=
    fun k ↦ frobenius_induce_conj_connected_and_diam_le_two hC (k : G)
  have hall_supp : ∀ c : (normalisingGraph G).ConnectedComponent,
      c.supp = subgroupVerts K ∨ ∃ k : K, c.supp = subgroupVerts (MulAut.conj (k : G) • C) := by
    intro c
    induction c using SimpleGraph.ConnectedComponent.ind with
    | h x =>
      rcases frobenius_vertex_mem_kernel_or_conj hC x with hxK | ⟨k, hxk⟩
      · exact Or.inl (hsupp_eq (subgroupVerts K) hK_cd.1 hclosedK x hxK)
      · exact Or.inr ⟨k, hsupp_eq _ (hC_cd k).1 (hclosedC k) x hxk⟩
  refine ⟨hall_supp, ?_, ?_, ?_⟩
  · obtain ⟨x, hx⟩ := subgroupVerts_nonempty
      (TauCeti.frobeniusKernelSubgroup_ne_bot hC.isTISubgroup hC.ne_top)
    exact ⟨_, hsupp_eq (subgroupVerts K) hK_cd.1 hclosedK x hx⟩
  · intro k
    obtain ⟨c, hc⟩ := subgroupVerts_nonempty hC.ne_bot
    exact ⟨_, hsupp_eq _ (hC_cd k).1 (hclosedC k) _ (mem_conj_smul_conjIso (k : G) hc)⟩
  · intro c
    rcases hall_supp c with hK_eq | ⟨k, hC_eq⟩
    · rw [hK_eq]; exact hK_cd.2
    · rw [hC_eq]; exact (hC_cd k).2

/-! ### 4. Connectivity Criterion and Diameter Bound for Frobenius Groups -/

private theorem frobenius_exists_central_normalized_of_prime_dvd_sub_one {G : Type*} [Group G]
    [Finite G] [Group.IsSolvable G] {C : Subgroup G} (hC : TauCeti.IsFrobeniusComplement C)
    {p r : ℕ} (hp : p.Prime) (hr : r.Prime)
    (hrK : r ∣ Nat.card (TauCeti.frobeniusKernelSubgroup hC.isTISubgroup)) (hpr : p ∣ r - 1)
    {c : NonTrivialElem G} (hcC : c.1 ∈ C) (hc_ord : orderOf c.1 = p) :
    ∃ n : NonTrivialElem G,
      n.1 ∈ TauCeti.frobeniusKernelSubgroup hC.isTISubgroup ∧
      (∀ k ∈ TauCeti.frobeniusKernelSubgroup hC.isTISubgroup, Commute n.1 k) ∧
      orderOf n.1 = r ∧
      c.1 ∈ Subgroup.normalizer (Subgroup.zpowers n.1 : Set G) := by
  classical
  have : Fact p.Prime := ⟨hp⟩
  have : Fact r.Prime := ⟨hr⟩
  let K := TauCeti.frobeniusKernelSubgroup hC.isTISubgroup
  have hK_norm : K.Normal := TauCeti.frobeniusKernelSubgroup_normal hC.isTISubgroup
  have : Group.IsNilpotent K := frobenius_kernel_isNilpotent hC
  let ZG : Subgroup G := (Subgroup.center K).map K.subtype
  have ⟨hZG_norm, hZG_comm⟩ := centerMap_normal_and_comm K
  let W : Subgroup G := elemAbelianSub ZG hZG_comm r
  have hW_ea : W.IsElemAbelian r := elemAbelianSub_isElemAbelian hZG_comm r
  have hW_norm : W.Normal := elemAbelianSub_normal hZG_comm r
  have hW_ne : W ≠ ⊥ := by
    obtain ⟨R⟩ := Sylow.nonempty (p := r) (G := K)
    have hR_ne : (R : Subgroup K) ≠ ⊥ := fun hbot ↦ by
      have hmult := Sylow.card_eq_multiplicity R
      rw [hbot, Subgroup.card_bot] at hmult
      have hpos : 0 < (Nat.card K).factorization r :=
        Nat.Prime.factorization_pos_of_dvd hr (Nat.card_pos.ne') hrK
      have hgt : 1 < r ^ (Nat.card K).factorization r := one_lt_pow₀ hr.one_lt hpos.ne'
      omega
    obtain ⟨⟨z, hz⟩, hz1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp
      (Group.IsNilpotent.inf_center_ne_bot_of_normal hR_ne)
    obtain ⟨y, hy_ord, hy_zpow⟩ := exists_prime_order_mem_zpowers ⟨z, fun h ↦ hz1 (Subtype.ext h)⟩
    have hyR : y.1 ∈ (R : Subgroup K) := (Subgroup.zpowers_le.mpr hz.1) hy_zpow
    have hyZ : y.1 ∈ Subgroup.center K := (Subgroup.zpowers_le.mpr hz.2) hy_zpow
    obtain ⟨k, hk⟩ := R.isPGroup ⟨y.1, hyR⟩
    have hy_ord_r : orderOf y.1 = r := (Nat.prime_dvd_prime_iff_eq hy_ord hr).mp
      (hy_ord.dvd_of_dvd_pow (orderOf_dvd_of_pow_eq_one (congrArg Subtype.val hk)))
    have hy_pow_r : y.1 ^ r = 1 := hy_ord_r ▸ pow_orderOf_eq_one y.1
    have hyG_pow : (y.1 : G) ^ r = 1 := congrArg (fun u : K ↦ (u : G)) hy_pow_r
    exact fun hbot ↦ y.2 (Subtype.ext (Subgroup.mem_bot.mp
      (hbot ▸ (⟨Subgroup.mem_map_of_mem K.subtype hyZ, hyG_pow⟩ : (y.1 : G) ∈ W))))
  have hex : ∃ d : ℕ, ∃ V : Subgroup G,
      V ≤ W ∧ V ≠ ⊥ ∧ c.1 ∈ Subgroup.normalizer (V : Set G) ∧ Nat.card V = d :=
    ⟨Nat.card W, W, le_rfl, hW_ne,
      (Subgroup.normalizer_eq_top_iff.mpr hW_norm) ▸ Subgroup.mem_top c.1, rfl⟩
  obtain ⟨V, hVW, hV_ne, hc_normV, hV_card_min⟩ := Nat.find_spec hex
  have hV_min : ∀ U : Subgroup G,
      U ≤ V → U ≠ ⊥ → c.1 ∈ Subgroup.normalizer (U : Set G) → U = V := fun U hUV hUne hcU ↦
    Subgroup.eq_of_le_of_card_ge hUV
      (hV_card_min ▸ Nat.find_min' hex ⟨U, hUV.trans hVW, hUne, hcU, rfl⟩)
  have hV_ea : V.IsElemAbelian r := hW_ea.mono hVW
  let m := V.elemAbelianRank r hV_ea
  have hV_card : Nat.card V = r ^ m := hV_ea.natCard_eq_pow_elemAbelianRank
  have hm_pos : 1 ≤ m := by
    by_contra hm0; have : m = 0 := by omega
    rw [this, pow_zero] at hV_card; exact hV_ne (Subgroup.eq_bot_of_card_eq V hV_card)
  by_cases hm1 : m = 1
  · obtain ⟨⟨n, hnV⟩, hn1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hV_ne
    have hn_ne : n ≠ 1 := fun h ↦ hn1 (Subtype.ext h)
    have hn_ord : orderOf n = r := orderOf_eq_prime (hV_ea.pow_eq_one hnV) hn_ne
    have hz_eq_V : Subgroup.zpowers n = V :=
      Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hnV)
        (by rw [Nat.card_zpowers, hn_ord, hV_card, hm1, pow_one])
    rcases Subgroup.mem_map.mp (hVW hnV).1 with ⟨nK, hnKZ, hnK_eq⟩
    refine ⟨⟨n, hn_ne⟩, hnK_eq ▸ nK.2, fun k hk ↦ ?_, hn_ord, hz_eq_V.symm ▸ hc_normV⟩
    change Commute n k; rw [← hnK_eq]
    exact congrArg Subtype.val (Subgroup.mem_center_iff.mp hnKZ ⟨k, hk⟩).symm
  · exfalso
    have hm_gt1 : 1 < m := by omega
    have hcp : c.1 ^ p = 1 := hc_ord ▸ pow_orderOf_eq_one c.1
    have hc_pow_norm : ∀ k : ℕ, c.1 ^ k ∈ Subgroup.normalizer (V : Set G) := fun k ↦
      (Subgroup.normalizer (V : Set G)).pow_mem hc_normV k
    obtain ⟨⟨v, hvV⟩, hv1⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hV_ne
    have hv_ne : v ≠ 1 := fun h ↦ hv1 (Subtype.ext h)
    let orb : Fin p → ↥V := fun i ↦
      ⟨c.1 ^ (i : ℕ) * v * (c.1 ^ (i : ℕ))⁻¹,
        (Subgroup.mem_normalizer_iff.mp (hc_pow_norm i) v).mp hvV⟩
    let cyc := finCycleEquiv hp.pos
    have horb_conj : ∀ i : Fin p, c.1 * (orb i).1 * c.1⁻¹ = (orb (cyc i)).1 := fun i ↦ by
      have hpow_step : c.1 * c.1 ^ (i : ℕ) = c.1 ^ (((i : ℕ) + 1) % p) := by
        rw [← pow_succ']
        by_cases hlt : (i : ℕ) + 1 < p
        · rw [Nat.mod_eq_of_lt hlt]
        · rw [show (i : ℕ) + 1 = p by omega, Nat.mod_self, pow_zero, hcp]
      change c.1 * (c.1 ^ (i : ℕ) * v * (c.1 ^ (i : ℕ))⁻¹) * c.1⁻¹ =
        c.1 ^ (((i : ℕ) + 1) % p) * v * (c.1 ^ (((i : ℕ) + 1) % p))⁻¹
      calc c.1 * (c.1 ^ (i : ℕ) * v * (c.1 ^ (i : ℕ))⁻¹) * c.1⁻¹
          = (c.1 * c.1 ^ (i : ℕ)) * v * (c.1 * c.1 ^ (i : ℕ))⁻¹ := by group
        _ = _ := by rw [hpow_step]
    let _ : CommGroup ↥V := hV_ea.commGroup
    have hpow_add_mod : ∀ (x : ↥V) (a b : ZMod r), x ^ (a + b).val = x ^ a.val * x ^ b.val :=
      fun x a b ↦ by
        rw [ZMod.val_add, ← pow_add]
        conv_rhs =>
          rw [(Nat.div_add_mod (a.val + b.val) r).symm, pow_add, pow_mul, hV_ea.coe_pow_eq_one x,
            one_pow, one_mul]
    let φ : (Fin p → Multiplicative (ZMod r)) →* ↥V :=
      { toFun := fun f ↦ ∏ i : Fin p, orb i ^ (Multiplicative.toAdd (f i)).val
        map_one' := by simp
        map_mul' := fun _ _ ↦ by
          simp only [Pi.mul_apply, toAdd_mul, hpow_add_mod, Finset.prod_mul_distrib] }
    let P : Subgroup G := Subgroup.zpowers c.1
    have hP_pgrp : IsPGroup p P := IsPGroup.of_card (by rw [Nat.card_zpowers, hc_ord, pow_one])
    have hP_normV : ∀ a : P, a.1 ∈ Subgroup.normalizer (V : Set G) :=
      fun a ↦ (Subgroup.zpowers_le.mpr hc_normV) a.2
    let actV : P →* MulAut ↥V :=
      { toFun := fun a ↦
          { toFun := fun x ↦ ⟨a.1 * x.1 * a.1⁻¹,
              (Subgroup.mem_normalizer_iff.mp (hP_normV a) x.1).mp x.2⟩
            invFun := fun x ↦ ⟨a.1⁻¹ * x.1 * a.1, by
              have := (Subgroup.mem_normalizer_iff.mp
                (Subgroup.inv_mem _ (hP_normV a)) x.1).mp x.2
              simpa using this⟩
            left_inv := fun _ ↦ Subtype.ext (by group)
            right_inv := fun _ ↦ Subtype.ext (by group)
            map_mul' := fun x y ↦ Subtype.ext (by
              change a.1 * (x.1 * y.1) * a.1⁻¹ = (a.1 * x.1 * a.1⁻¹) * (a.1 * y.1 * a.1⁻¹)
              group) }
        map_one' := MulEquiv.ext fun _ ↦ Subtype.ext (by simp)
        map_mul' := fun a b ↦ MulEquiv.ext fun x ↦ Subtype.ext (by
          change (a.1 * b.1) * x.1 * (a.1 * b.1)⁻¹ = a.1 * (b.1 * x.1 * b.1⁻¹) * a.1⁻¹
          group) }
    let αV : MulAut ↥V := actV ⟨c.1, Subgroup.mem_zpowers c.1⟩
    have hαV_orb : ∀ i : Fin p, αV (orb i) = orb (cyc i) := fun i ↦ Subtype.ext (horb_conj i)
    have hnorm_of_fix : ∀ L : Subgroup ↥V, L.map αV.toMonoidHom = L →
        c.1 ∈ Subgroup.normalizer ((L.map V.subtype) : Set G) := fun L hLfix ↦ by
      rw [Subgroup.mem_normalizer_iff]; intro g; constructor
      · rintro ⟨x, hxL, hxg⟩; rw [← hxg]
        exact ⟨αV x, hLfix ▸ Subgroup.mem_map_of_mem _ hxL, rfl⟩
      · rintro ⟨y, hyL, hy_eq⟩
        rcases Subgroup.mem_map.mp (hLfix.symm ▸ hyL) with ⟨x, hxL, hxy⟩
        have h1 : c.1 * x.1 * c.1⁻¹ = c.1 * g * c.1⁻¹ :=
          (congrArg (fun u : ↥V ↦ u.1) hxy).trans hy_eq
        have hgx : g = x.1 := by
          calc g = c.1⁻¹ * (c.1 * g * c.1⁻¹) * c.1 := by group
            _ = c.1⁻¹ * (c.1 * x.1 * c.1⁻¹) * c.1 := by rw [← h1]
            _ = x.1 := by group
        rw [hgx]; exact ⟨x, hxL, rfl⟩
    let U : Subgroup G := φ.range.map V.subtype
    have hU_ne : U ≠ ⊥ := by
      let f₀ : Fin p → Multiplicative (ZMod r) :=
        fun i ↦ if i = ⟨0, hp.pos⟩ then Multiplicative.ofAdd 1 else 1
      have hφf₀ : (φ f₀).1 = v := by
        have h1 : φ f₀ = orb ⟨0, hp.pos⟩ := by
          change (∏ i : Fin p, orb i ^ (Multiplicative.toAdd (f₀ i)).val) = orb ⟨0, hp.pos⟩
          rw [Finset.prod_eq_single ⟨0, hp.pos⟩
            (fun i _ hi ↦ by dsimp only [f₀]; rw [ite_eq_right_iff.mpr fun h ↦ (hi h).elim]; simp)
            (fun h ↦ (h (Finset.mem_univ _)).elim)]
          dsimp only [f₀]; rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]; simp [ZMod.val_one]
        rw [h1]; simp [orb]
      exact fun hbot ↦ hv_ne (Subgroup.mem_bot.mp
        (hbot ▸ (hφf₀ ▸ Subgroup.mem_map_of_mem V.subtype ⟨f₀, rfl⟩ : v ∈ U)))
    have hαV_φ : ∀ f : Fin p → Multiplicative (ZMod r), αV (φ f) = φ (f ∘ cyc.symm) := fun f ↦ by
      change αV (∏ i : Fin p, orb i ^ (Multiplicative.toAdd (f i)).val) =
        ∏ j : Fin p, orb j ^ (Multiplicative.toAdd (f (cyc.symm j))).val
      rw [map_prod]
      calc ∏ i : Fin p, αV (orb i ^ (Multiplicative.toAdd (f i)).val)
          = ∏ i : Fin p, orb (cyc i) ^ (Multiplicative.toAdd (f i)).val :=
            Finset.prod_congr rfl fun i _ ↦ by rw [map_pow, hαV_orb i]
        _ = ∏ j : Fin p, orb j ^ (Multiplicative.toAdd (f (cyc.symm j))).val :=
            Fintype.prod_equiv cyc _ _ fun i ↦ by simp
    have hφ_range_fix : φ.range.map αV.toMonoidHom = φ.range := by
      ext y; simp only [Subgroup.mem_map, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom]
      constructor
      · rintro ⟨_, ⟨f, rfl⟩, rfl⟩; exact ⟨f ∘ cyc.symm, (hαV_φ f).symm⟩
      · rintro ⟨f, rfl⟩
        exact ⟨φ (f ∘ cyc), ⟨f ∘ cyc, rfl⟩, by
          rw [hαV_φ, show (f ∘ cyc) ∘ cyc.symm = f from funext fun _ ↦ by simp]⟩
    have hU_eq_V : U = V :=
      hV_min U (by rintro _ ⟨x, _, rfl⟩; exact x.2) hU_ne (hnorm_of_fix φ.range hφ_range_fix)
    have hφ_surj : Function.Surjective φ := fun x ↦ by
      rcases (hU_eq_V.symm ▸ x.2 : x.1 ∈ U) with ⟨y, ⟨f, rfl⟩, hyx⟩
      exact ⟨f, Subtype.ext hyx⟩
    have hdom_card : Nat.card (Fin p → Multiplicative (ZMod r)) = r ^ p := by
      rw [Nat.card_fun, Nat.card_fin, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]
    have hm_le_p : m ≤ p := by
      have hcard_le := Nat.card_le_card_of_surjective φ hφ_surj
      rw [hV_card, hdom_card] at hcard_le
      exact (Nat.pow_le_pow_iff_right hr.one_lt).mp hcard_le
    let 𝒞 : Type _ := {L : Subgroup ↥V // Nat.card L = r}
    have : Finite 𝒞 := inferInstance
    have h𝒞_count : (r - 1) * Nat.card 𝒞 = r ^ m - 1 := by
      let _ : Fintype ↥V := Fintype.ofFinite ↥V
      let _ : Fintype 𝒞 := Fintype.ofFinite 𝒞
      have hbij : Nonempty ({x : ↥V // x ≠ 1} ≃ Σ L : 𝒞, {x : ↥L.1 // x ≠ 1}) :=
        ⟨⟨fun x ↦ ⟨⟨Subgroup.zpowers x.1, by
            rw [Nat.card_zpowers, orderOf_eq_prime (hV_ea.coe_pow_eq_one x.1) x.2]⟩,
            ⟨⟨x.1, Subgroup.mem_zpowers x.1⟩, fun h ↦ x.2 (congrArg Subtype.val h)⟩⟩,
          fun q ↦ ⟨q.2.1.1, fun h ↦ q.2.2 (Subtype.ext h)⟩,
          fun _ ↦ rfl, fun ⟨⟨L, hL⟩, ⟨⟨x, hxL⟩, hx1⟩⟩ ↦ by
            have hzL : Subgroup.zpowers x = L :=
              Subgroup.eq_of_le_of_card_ge (Subgroup.zpowers_le.mpr hxL)
                (by rw [Nat.card_zpowers,
                  orderOf_eq_prime (hV_ea.coe_pow_eq_one x) (fun h ↦ hx1 (Subtype.ext h)), hL])
            subst hzL; rfl⟩⟩
      have hcard_ne_one : ∀ (T : Type _) [One T] [Fintype T],
          Nat.card {x : T // x ≠ 1} = Fintype.card T - 1 := fun T _ _ ↦ by
        rw [Nat.card_eq_fintype_card]
        have hadd := Fintype.card_subtype_compl (fun x : T ↦ x = 1)
        have hcard1 : Fintype.card {x : T // x = 1} = 1 :=
          Fintype.card_congr ⟨fun _ ↦ (), fun _ ↦ ⟨1, rfl⟩,
            fun ⟨_, h⟩ ↦ Subtype.ext h.symm, fun _ ↦ rfl⟩
        change Fintype.card {x : T // ¬ x = 1} = Fintype.card T - 1; omega
      have h3 : Nat.card (Σ L : 𝒞, {x : ↥L.1 // x ≠ 1}) = (r - 1) * Nat.card 𝒞 := by
        let _ : ∀ L : 𝒞, Fintype ↥L.1 := fun L ↦ Fintype.ofFinite _
        let _ : ∀ L : 𝒞, Fintype {x : ↥L.1 // x ≠ 1} := fun L ↦ Fintype.ofFinite _
        rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
        have hsum : ∑ L : 𝒞, Fintype.card {x : ↥L.1 // x ≠ 1} = ∑ _L : 𝒞, (r - 1) :=
          Finset.sum_congr rfl fun L _ ↦ by
            rw [← Nat.card_eq_fintype_card, hcard_ne_one ↥L.1, ← Nat.card_eq_fintype_card, L.2]
        rw [hsum, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul,
          mul_comm]
      rw [← h3, ← Nat.card_congr hbij.some, hcard_ne_one ↥V, ← Nat.card_eq_fintype_card, hV_card]
    have h𝒞_sum : Nat.card 𝒞 = ∑ i ∈ Finset.range m, r ^ i :=
      mul_left_cancel₀ (by have := hr.two_le; omega : r - 1 ≠ 0)
        (h𝒞_count.trans (geom_sum_mul_sub_one r m hr.pos).symm)
    have h𝒞_mod_m : Nat.card 𝒞 ≡ m [MOD p] := by
      rw [h𝒞_sum]
      have hr_mod : r ≡ 1 [MOD p] := ((Nat.modEq_iff_dvd' hr.one_le).mpr hpr).symm
      have hstep : ∀ k : ℕ, (∑ i ∈ Finset.range k, r ^ i) ≡
          (∑ _i ∈ Finset.range k, 1) [MOD p] := fun k ↦ by
        induction k with
        | zero => simp [Nat.ModEq]
        | succ k ih =>
          rw [Finset.sum_range_succ, Finset.sum_range_succ]
          exact ih.add (by simpa [one_pow] using hr_mod.pow k)
      simpa using hstep m
    let _ : MulAction P 𝒞 :=
      { smul := fun a L ↦ ⟨L.1.map (actV a).toMonoidHom, by
          rw [← Nat.card_congr (Subgroup.equivMapOfInjective L.1 (actV a).toMonoidHom
            (actV a).injective).toEquiv]; exact L.2⟩
        one_smul := fun L ↦ Subtype.ext (by
          change L.1.map (actV 1).toMonoidHom = L.1; rw [map_one]; exact Subgroup.map_id L.1)
        mul_smul := fun a b L ↦ Subtype.ext (by
          change L.1.map (actV (a * b)).toMonoidHom =
            (L.1.map (actV b).toMonoidHom).map (actV a).toMonoidHom
          rw [map_mul, Subgroup.map_map]; rfl) }
    have hfix_empty : MulAction.fixedPoints P 𝒞 = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun L hL ↦
      by
        have hfix_c : L.1.map αV.toMonoidHom = L.1 :=
          congrArg Subtype.val ((MulAction.mem_fixedPoints.mp hL) ⟨c.1, Subgroup.mem_zpowers c.1⟩)
        let LG : Subgroup G := L.1.map V.subtype
        have hLG_card : Nat.card LG = r := by
          rw [← Nat.card_congr (Subgroup.equivMapOfInjective L.1 V.subtype
            V.subtype_injective).toEquiv]; exact L.2
        have hLG_ne : LG ≠ ⊥ := fun hbot ↦ hr.ne_one (by rw [← hLG_card, hbot, Subgroup.card_bot])
        have hLG_eq_V : LG = V :=
          hV_min LG (by rintro _ ⟨x, _, rfl⟩; exact x.2) hLG_ne (hnorm_of_fix L.1 hfix_c)
        have hcard_eq : r ^ m = r := by rw [← hV_card, ← hLG_eq_V, hLG_card]
        have hlt : r < r ^ m := by
          calc r = r ^ 1 := (pow_one r).symm
            _ < r ^ m := Nat.pow_lt_pow_right hr.one_lt hm_gt1
        omega
    have h𝒞_mod0 : Nat.card 𝒞 ≡ 0 [MOD p] := by
      have h := hP_pgrp.card_modEq_card_fixedPoints 𝒞
      rwa [hfix_empty, Nat.card_coe_set_eq, Set.ncard_empty] at h
    have hm_eq_p : m = p := le_antisymm hm_le_p
      (Nat.le_of_dvd hm_pos (Nat.modEq_zero_iff_dvd.mp (h𝒞_mod_m.symm.trans h𝒞_mod0)))
    have hφ_inj : Function.Injective φ := by
      let _ : Fintype (Fin p → Multiplicative (ZMod r)) := Fintype.ofFinite _
      let _ : Fintype ↥V := Fintype.ofFinite _
      have hft_eq : Fintype.card (Fin p → Multiplicative (ZMod r)) = Fintype.card ↥V := by
        rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, hdom_card, hV_card, hm_eq_p]
      exact (Fintype.bijective_iff_surjective_and_card φ).mpr ⟨hφ_surj, hft_eq⟩ |>.1
    let ones : Fin p → Multiplicative (ZMod r) := fun _ ↦ Multiplicative.ofAdd 1
    have hones_ne : ones ≠ 1 := fun h1 ↦ one_ne_zero (α := ZMod r) <| by
      simpa [ones] using congrArg Multiplicative.toAdd (congrFun h1 ⟨0, hp.pos⟩)
    let w : ↥V := φ ones
    have hw_ne : w ≠ 1 := fun h1 ↦ hones_ne (hφ_inj (h1.trans (map_one φ).symm))
    have hw_fix : c.1 * w.1 * c.1⁻¹ = w.1 := congrArg Subtype.val <| by
      change αV w = w
      have hw_eq : w = ∏ i : Fin p, orb i := by
        change (∏ i : Fin p, orb i ^ (1 : ZMod r).val) = ∏ i : Fin p, orb i; simp [ZMod.val_one]
      rw [hw_eq, map_prod]
      calc ∏ i : Fin p, αV (orb i) = ∏ i : Fin p, orb (cyc i) :=
            Finset.prod_congr rfl fun i _ ↦ hαV_orb i
        _ = ∏ i : Fin p, orb i := Fintype.prod_equiv cyc _ _ fun _ ↦ rfl
    have hwK : w.1 ∈ TauCeti.frobeniusKernel C := by
      rw [← TauCeti.coe_frobeniusKernelSubgroup hC.isTISubgroup]
      rcases Subgroup.mem_map.mp (hVW w.2).1 with ⟨a, _, ha⟩; exact ha ▸ a.2
    exact hC.isTISubgroup.conj_ne_self_of_mem_frobeniusKernel hcC c.2 hwK
      (fun h1 ↦ hw_ne (Subtype.ext h1)) hw_fix

/-- The normalising graph of a finite soluble Frobenius group `G = KC` is disconnected if and only
if `p ∤ r - 1` for all primes `p ∣ |C|` and `r ∣ |K|`. -/
theorem frobenius_not_preconnected_iff {G : Type*} [Group G] [Finite G] [Group.IsSolvable G]
    {C : Subgroup G} (hC : TauCeti.IsFrobeniusComplement C) :
    ¬ (normalisingGraph G).Preconnected ↔
      ∀ p r : ℕ, p.Prime → r.Prime → p ∣ Nat.card C →
        r ∣ Nat.card (TauCeti.frobeniusKernelSubgroup hC.isTISubgroup) → ¬ (p ∣ r - 1) := by
  let K := TauCeti.frobeniusKernelSubgroup hC.isTISubgroup
  constructor
  · intro hdisc p r hp hr hpC hrK hpr
    apply hdisc
    rw [frobenius_preconnected_iff_exists_adj_complement_kernel hC]
    have : Fact p.Prime := ⟨hp⟩
    let _ := Fintype.ofFinite C
    rw [Nat.card_eq_fintype_card] at hpC
    obtain ⟨c₀, hc₀_ord⟩ := exists_prime_orderOf_dvd_card p hpC (G := C)
    have hc_ne : (c₀ : G) ≠ 1 := fun h1 ↦ hp.ne_one <| by
      have : c₀ = 1 := Subtype.ext h1; rw [this, orderOf_one] at hc₀_ord; exact hc₀_ord.symm
    obtain ⟨n, hnK, _, _, hc_norm_n⟩ :=
      frobenius_exists_central_normalized_of_prime_dvd_sub_one hC hp hr hrK hpr
        (c := ⟨(c₀ : G), hc_ne⟩) c₀.2 (by rw [Subgroup.orderOf_coe, hc₀_ord])
    have hcn_ne : (⟨(c₀ : G), hc_ne⟩ : NonTrivialElem G) ≠ n := fun h ↦ hc_ne <|
      Subgroup.disjoint_def.mp (TauCeti.frobeniusKernel_isComplement' hC.isTISubgroup).disjoint
        (congrArg Subtype.val h ▸ hnK) c₀.2
    exact ⟨⟨(c₀ : G), hc_ne⟩, c₀.2, n, hnK, hcn_ne, Or.inr (Subgroup.zpowers_le.mpr hc_norm_n)⟩
  · intro hno hconn
    rw [frobenius_preconnected_iff_exists_adj_complement_kernel hC] at hconn
    obtain ⟨c₀, hc₀C, k₀, hk₀K, hadj₀⟩ := hconn
    obtain ⟨c, hc_ord, hc_zpow⟩ := exists_prime_order_mem_zpowers c₀
    obtain ⟨k, hk_ord, hk_zpow⟩ := exists_prime_order_mem_zpowers k₀
    have hcC : c.1 ∈ C := (Subgroup.zpowers_le.mpr hc₀C) hc_zpow
    have hkK : k.1 ∈ K := (Subgroup.zpowers_le.mpr hk₀K) hk_zpow
    have hed1 : (normalisingGraph G).edist c₀ k ≤ 1 :=
      normalisingGraph_edist_le_one_of_mem_zpowers_right
        ((normalisingGraph G).edist_le hadj₀.toWalk) hk_zpow
    have hed2 : (normalisingGraph G).edist k c ≤ 1 :=
      normalisingGraph_edist_le_one_of_mem_zpowers_right
        (SimpleGraph.edist_comm (G := normalisingGraph G) ▸ hed1) hc_zpow
    have hck_ne : c ≠ k := fun h ↦ c.2 <|
      Subgroup.disjoint_def.mp (TauCeti.frobeniusKernel_isComplement' hC.isTISubgroup).disjoint
        (h ▸ hkK) hcC
    have hed_eq1 : (normalisingGraph G).edist c k = 1 :=
      le_antisymm (SimpleGraph.edist_comm (G := normalisingGraph G) ▸ hed2)
        (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr
          fun h0 ↦ hck_ne (SimpleGraph.edist_eq_zero_iff.mp h0)))
    rcases (SimpleGraph.edist_eq_one_iff_adj.mp hed_eq1).2 with hk_norm | hc_norm
    · have hconj_in : k.1 * c.1 * k.1⁻¹ ∈ C := (Subgroup.zpowers_le.mpr hcC)
        (((Subgroup.mem_normalizer_iff.mp (Subgroup.zpowers_le.mp hk_norm)) c.1).mp
          (Subgroup.mem_zpowers c.1))
      have hk_notC : k.1 ∉ C := fun hkC ↦ k.2 <|
        Subgroup.disjoint_def.mp (TauCeti.frobeniusKernel_isComplement' hC.isTISubgroup).disjoint
          hkK hkC
      exact c.2 (hC.isTISubgroup.eq_one hk_notC hcC hconj_in)
    · have hzK_sub : (Subgroup.zpowers k.1 : Set G) ⊆ TauCeti.frobeniusKernel C := by
        rw [← TauCeti.coe_frobeniusKernelSubgroup hC.isTISubgroup]
        exact Subgroup.zpowers_le.mpr hkK
      have hres := hC.isTISubgroup.isCyclic_and_card_dvd_sub_one_of_prime_card_normal
        (Subgroup.zpowers_le.mpr hcC) hzK_sub hc_norm (by rw [Nat.card_zpowers]; exact hk_ord)
      have hpC : orderOf c.1 ∣ Nat.card C :=
        Subgroup.orderOf_coe (⟨c.1, hcC⟩ : C) ▸ orderOf_dvd_natCard _
      have hrK : orderOf k.1 ∣ Nat.card K :=
        Subgroup.orderOf_coe (⟨k.1, hkK⟩ : K) ▸ orderOf_dvd_natCard _
      exact hno (orderOf c.1) (orderOf k.1) hc_ord hk_ord hpC hrK
        (by simpa only [Nat.card_zpowers] using hres.2)

/-- If the normalising graph of a finite soluble Frobenius group is connected, then its diameter is
at most `4`. -/
theorem frobenius_diam_le_four_of_preconnected {G : Type*} [Group G] [Finite G]
    [Group.IsSolvable G] {C : Subgroup G} (hC : TauCeti.IsFrobeniusComplement C)
    (hconn : (normalisingGraph G).Preconnected) :
    (normalisingGraph G).diam ≤ 4 := by
  let K := TauCeti.frobeniusKernelSubgroup hC.isTISubgroup
  have hex_yn : ∃ (y n : NonTrivialElem G),
      y.1 ∈ C ∧ n.1 ∈ K ∧
      (∀ x : NonTrivialElem G, x.1 ∈ C → (normalisingGraph G).edist x y ≤ 1) ∧
      (∀ k ∈ K, Commute n.1 k) ∧ (normalisingGraph G).edist y n ≤ 1 := by
    rcases Nat.even_or_odd (Nat.card C) with heven | hodd
    · obtain ⟨⟨t, ht_ord, _⟩, hcenter⟩ :=
        frobenius_complement_existsUnique_involution_mem_center_of_even hC heven
      have ht_center := hcenter t ht_ord
      have ht_ne : (t : G) ≠ 1 := fun h1 ↦ by
        have : t = 1 := Subtype.ext h1; rw [this, orderOf_one] at ht_ord; omega
      have hK_comm := frobenius_kernel_isMulCommutative_of_even hC heven
      obtain ⟨n, hnK⟩ := subgroupVerts_nonempty
        (TauCeti.frobeniusKernelSubgroup_ne_bot hC.isTISubgroup hC.ne_top)
      refine ⟨⟨(t : G), ht_ne⟩, n, t.2, hnK, fun x hxC ↦
        normalisingGraph_edist_le_one_of_commute
          (congrArg Subtype.val (Subgroup.mem_center_iff.mp ht_center ⟨x.1, hxC⟩)),
        fun k hkK ↦ congrArg Subtype.val (hK_comm.1.1 ⟨n.1, hnK⟩ ⟨k, hkK⟩), ?_⟩
      rw [SimpleGraph.edist_comm]; apply normalisingGraph_edist_le_one_of_mem_normalizer
      have hinv := frobenius_conj_eq_inv_of_orderOf_two hC ht_ord
      refine Subgroup.mem_normalizer_iff.mpr fun g ↦ ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
      · change (t : G) * g * (t : G)⁻¹ ∈ Subgroup.zpowers n.1
        rw [hinv g ((Subgroup.zpowers_le.mpr hnK) hg)]; exact (Subgroup.zpowers n.1).inv_mem hg
      · have hgK : g ∈ K := by
          have hK_norm := TauCeti.frobeniusKernelSubgroup_normal hC.isTISubgroup
          have : g = (t : G)⁻¹ * ((t : G) * g * (t : G)⁻¹) * ((t : G)⁻¹)⁻¹ := by group
          exact this ▸ hK_norm.conj_mem _ ((Subgroup.zpowers_le.mpr hnK) hg) (t : G)⁻¹
        exact inv_inv g ▸ (Subgroup.zpowers n.1).inv_mem (hinv g hgK ▸ hg)
    · have hex_pr : ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ p ∣ Nat.card C ∧ r ∣ Nat.card K ∧
          p ∣ r - 1 := by
        by_contra hall; push Not at hall; exact ((frobenius_not_preconnected_iff hC).mpr hall) hconn
      obtain ⟨p, r, hp, hr, hpC, hrK, hpr⟩ := hex_pr
      have : Fact p.Prime := ⟨hp⟩
      let _ := Fintype.ofFinite C
      obtain ⟨s, hs_ord⟩ :=
        exists_prime_orderOf_dvd_card p (Nat.card_eq_fintype_card (α := C) ▸ hpC) (G := C)
      have hs_ne : (s : G) ≠ 1 := fun h1 ↦ hp.ne_one <| by
        have : s = 1 := Subtype.ext h1; rw [this, orderOf_one] at hs_ord; exact hs_ord.symm
      have hs_normC : (Subgroup.zpowers s).Normal :=
        normal_zpowers_of_prime_order_of_odd_frobeniusComplement hC hodd (hs_ord ▸ hp)
      obtain ⟨n, hnK, hn_cent, _, hs_norm_n⟩ :=
        frobenius_exists_central_normalized_of_prime_dvd_sub_one hC hp hr hrK hpr
          (c := ⟨(s : G), hs_ne⟩) s.2 (by rw [Subgroup.orderOf_coe, hs_ord])
      refine ⟨⟨(s : G), hs_ne⟩, n, s.2, hnK, fun x hxC ↦ ?_, hn_cent,
        SimpleGraph.edist_comm (G := normalisingGraph G) ▸
          normalisingGraph_edist_le_one_of_mem_normalizer hs_norm_n⟩
      rw [SimpleGraph.edist_comm]; apply normalisingGraph_edist_le_one_of_mem_normalizer
      refine Subgroup.mem_normalizer_iff.mpr fun g ↦ ⟨fun hg ↦ ?_, fun hg ↦ ?_⟩
      · obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
        obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp
          (hs_normC.conj_mem (s ^ m) ⟨m, rfl⟩ ⟨x.1, hxC⟩)
        exact ⟨j, congrArg Subtype.val hj⟩
      · obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hg
        have hm' : (s : G) ^ m = x.1 * g * x.1⁻¹ := hm
        obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp
          (hs_normC.conj_mem (s ^ m) ⟨m, rfl⟩ (⟨x.1, hxC⟩ : C)⁻¹)
        have h1 : (s : G) ^ j = x.1⁻¹ * ((s : G) ^ m) * x.1 := by
          simpa using congrArg Subtype.val hj
        refine ⟨j, ?_⟩; change (s : G) ^ j = g; rw [h1, hm']; group
  obtain ⟨y, n, _, _, hy_dist, hn_cent, hyn_dist⟩ := hex_yn
  have hed_n : ∀ x : NonTrivialElem G, (normalisingGraph G).edist x n ≤ 2 := fun x ↦ by
    rcases frobenius_vertex_mem_kernel_or_conj hC x with hxK | ⟨k, hxk⟩
    · exact (normalisingGraph_edist_le_one_of_commute (hn_cent x.1 hxK).symm).trans (by decide)
    · let iso := normalisingGraphConjIso (k : G)
      have h1 : (normalisingGraph G).edist x (iso y) ≤ 1 := by
        rw [← iso.apply_symm_apply x, iso.edist_eq]
        exact hy_dist (iso.symm x) ((mem_conj_smul_iff (k : G) C x.1).mp hxk)
      have hiso_n : iso n = n := Subtype.ext <| by
        change (k : G) * n.1 * (k : G)⁻¹ = n.1; rw [← (hn_cent (k : G) k.2).eq]; group
      have h2 : (normalisingGraph G).edist (iso y) n ≤ 1 := by
        rw [← hiso_n, iso.edist_eq]; exact hyn_dist
      exact ((normalisingGraph G).edist_triangle.trans (add_le_add h1 h2)).trans (by norm_num)
  exact ENat.toNat_le_of_le_natCast <| SimpleGraph.ediam_le_of_edist_le fun x z ↦
    ((normalisingGraph G).edist_triangle.trans <| by
      rw [SimpleGraph.edist_comm (u := n) (v := z)]
      exact (add_le_add (hed_n x) (hed_n z)).trans (by norm_num))

end Papers.arxiv_2411_19837
