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

public import PaperLib.GroupTheory.PGroup.Extraspecial
public import PaperLib.GroupTheory.PGroup.ExtraspecialNerve.Models
public import PaperLib.GroupTheory.SpecificGroups.ModularPGroup
public import PaperLib.GroupTheory.SpecificGroups.PrimeCube
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Element Orders in Extraspecial Groups: Section 2 Central Product Models and Equivalences

This module formalizes the central product constructions, cocycle model identifications, and
factor-exchange isomorphism remarks from Section 2 (`Lemma 2.1`, lines 102–127) of Mihai-Silviu
Lazorec, *Element orders in extraspecial groups* (`arXiv:2405.04141`,
`main.tex`).

## Main declarations

* `centralProductMulEquivOfAut`, `centerIsoOfPrimeOrder`, `centerIsoCyclicPrimeSq`,
  `natCard_eq_of_equiv`: central product invariance under center-restricting automorphisms and
  canonical prime-order center isomorphisms.
* `D8Pow`, `natCard_d8Pow`, `isExtraspecialPGroup_d8Pow`, `D8PowQ8`, `natCard_d8PowQ8`,
  `isExtraspecialPGroup_d8PowQ8`, `d8PowQ8SuccMulEquiv`, `D8PowC4`, `natCard_d8PowC4`,
  `d8PowC4SuccMulEquiv`, `HePow`, `natCard_hePow`, `isExtraspecialPGroup_hePow`, `ModPow`,
  `natCard_modPow`, `isExtraspecialPGroup_modPow`, `HePowCp2`, `natCard_hePowCp2`: iterated
  central products $D_8^{\circ n}$, $D_8^{\circ (n-1)} \circ Q_8$, $D_8^{\circ n} \circ C_4$,
  $He_p^{\circ n}$, $M_{p^3}^{\circ n}$, and $He_p^{\circ n} \circ C_{p^2}$.
* `d8PowMulEquivExtraspecialPlusTwo`, `d8PowQ8MulEquivExtraspecialMinusTwo`,
  `d8PowC4MulEquivAlmostExtraspecialTwo`, `hePowMulEquivExtraspecialPlus`: isomorphisms with the
  explicit symplectic cocycle models in `PaperLib.GroupTheory.PGroup.ExtraspecialNerve.Models`.
* `d8CentralC4MulEquivQ8CentralC4`, `d8PowC4MulEquivD8PowQ8CentralC4`,
  `heCentralCp2MulEquivModCentralCp2`, `hePowCp2MulEquivModPowCentralCp2`,
  `q8CentralQ8MulEquivD8CentralD8`, `modCentralModMulEquivModCentralHe`: central-product
  isomorphisms $D_8 \circ C_4 \simeq_* Q_8 \circ C_4$, $D_8^{\circ n} \circ C_4 \simeq_*
  (D_8^{\circ (n-1)} \circ Q_8) \circ C_4$, $He_p \circ C_{p^2} \simeq_* M_{p^3} \circ C_{p^2}$,
  $He_p^{\circ n} \circ C_{p^2} \simeq_* M_{p^3}^{\circ n} \circ C_{p^2}$, $Q_8 \circ Q_8 \simeq_*
  D_8 \circ D_8$, and $M_{p^3} \circ M_{p^3} \simeq_* M_{p^3} \circ He_p$.
-/

public section

namespace Papers.arxiv_2405_04141

open Subgroup
open scoped commutatorElement

/-! ### 1. Central Product Invariance and Canonical Center Isomorphisms -/

section CentralProductInvariance

/-- Canonical isomorphism from a group `H` of prime order `p` to `Multiplicative (ZMod p)`. -/
noncomputable def primeOrderMulEquivZModAux {H : Type*} [Group H] [Finite H]
    {p : ℕ} [Fact p.Prime] (hcard : Nat.card H = p) : H ≃* Multiplicative (ZMod p) := by
  have hp : p.Prime := Fact.out
  have hcyc : IsCyclic H := isCyclic_of_prime_card hcard
  let g := Classical.choose (IsCyclic.exists_generator (α := H))
  have hg : ∀ x : H, x ∈ zpowers g := Classical.choose_spec (IsCyclic.exists_generator (α := H))
  have hord : orderOf g = p := by rw [orderOf_eq_card_of_forall_mem_zpowers hg, hcard]
  exact
    { toFun := fun x ↦ Multiplicative.ofAdd (TauCeti.cyclicLog g hg x : ZMod p)
      invFun := fun y ↦ g ^ (Multiplicative.toAdd y).val
      left_inv := fun x ↦ by
        simp only [toAdd_ofAdd]
        have hlt : TauCeti.cyclicLog g hg x < p := hord ▸ TauCeti.cyclicLog_lt g hg x
        rw [ZMod.val_natCast_of_lt hlt, TauCeti.pow_cyclicLog]
      right_inv := fun y ↦ Multiplicative.toAdd.injective <| by
        simp only [toAdd_ofAdd, TauCeti.cyclicLog_pow, hord, ZMod.natCast_mod,
          ZMod.natCast_zmod_val]
      map_mul' := fun a b ↦ by
        rw [TauCeti.cyclicLog_mul, hord, ZMod.natCast_mod, Nat.cast_add, ofAdd_add] }

/-- Canonical isomorphism between centers of prime order `p` in two finite groups. -/
noncomputable def centerIsoOfPrimeOrder {p : ℕ} [Fact p.Prime] {G₁ G₂ : Type*}
    [Group G₁] [Group G₂] [Finite G₁] [Finite G₂]
    (hZ₁ : Nat.card ↥(Subgroup.center G₁) = p) (hZ₂ : Nat.card ↥(Subgroup.center G₂) = p) :
    ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂) :=
  (primeOrderMulEquivZModAux hZ₁).trans (primeOrderMulEquivZModAux hZ₂).symm

lemma natCard_zpowers_primeSq (p : ℕ) [Fact p.Prime] :
    Nat.card ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))) = p := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  rw [Nat.card_zpowers]
  refine orderOf_eq_prime ?_ (fun h ↦ ?_)
  · exact Multiplicative.toAdd.injective <| by
      simp only [toAdd_pow, toAdd_ofAdd, toAdd_one, nsmul_eq_mul, ← sq, ← Nat.cast_pow,
        ZMod.natCast_self]
  · have hval := congrArg (fun x : Multiplicative (ZMod (p ^ 2)) ↦ (Multiplicative.toAdd x).val) h
    simp only [toAdd_ofAdd, toAdd_one, ZMod.val_zero, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by nlinarith [hp.one_lt] : p < p ^ 2)] at hval
    exact hp.ne_zero hval

/-- Canonical isomorphism from `Z(G)` of an extraspecial `p`-group `G` (`p` prime) to the unique
order-`p` subgroup `⟨ofAdd (p : ZMod (p ^ 2))⟩ ≤ Z(Multiplicative (ZMod (p ^ 2)))`. -/
noncomputable def centerIsoCyclicPrimeSq {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hG : IsExtraspecialPGroup p G) :
    ↥(Subgroup.center G) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))) :=
  have := hG.finite_center
  (primeOrderMulEquivZModAux (isExtraspecialPGroup_iff.mp hG).2.2.2).trans
    (primeOrderMulEquivZModAux (natCard_zpowers_primeSq p)).symm

/-- Transport of `Group.CentralProduct` along isomorphisms of both factors compatible with the
chosen central subgroups. -/
def centralProductMulEquivOfMulEquiv {G₁ G₂ G₁' G₂' : Type*} [Group G₁] [Group G₂]
    [Group G₁'] [Group G₂'] {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}
    {Z₁' : Subgroup G₁'} {Z₂' : Subgroup G₂'}
    (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂)
    (hZ₁' : Z₁' ≤ Subgroup.center G₁') (hZ₂' : Z₂' ≤ Subgroup.center G₂')
    (θ : Z₁ ≃* Z₂) (e₁ : G₁ ≃* G₁') (e₂ : G₂ ≃* G₂')
    (eZ₁ : Z₁ ≃* Z₁') (eZ₂ : Z₂ ≃* Z₂')
    (heZ₁ : ∀ z : Z₁, e₁ (z : G₁) = (eZ₁ z : G₁'))
    (heZ₂ : ∀ z : Z₂, e₂ (z : G₂) = (eZ₂ z : G₂')) :
    Group.CentralProduct hZ₁ hZ₂ θ ≃*
      Group.CentralProduct hZ₁' hZ₂' (eZ₁.symm.trans (θ.trans eZ₂)) := by
  let g : G₁ × G₂ ≃* G₁' × G₂' := MulEquiv.prodCongr e₁ e₂
  have hmap : (Subgroup.centralProductDiag hZ₁ hZ₂ θ).map g.toMonoidHom =
      Subgroup.centralProductDiag hZ₁' hZ₂' (eZ₁.symm.trans (θ.trans eZ₂)) := by
    ext ⟨x, y⟩
    simp only [Subgroup.mem_map, Subgroup.mem_centralProductDiag_iff, MulEquiv.coe_toMonoidHom, g]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨z, rfl⟩, hxy⟩
      refine ⟨eZ₁ z, Prod.ext ((heZ₁ z).symm.trans (congrArg Prod.fst hxy)) ?_⟩
      have hy := congrArg Prod.snd hxy
      change e₂ ((θ z : G₂)⁻¹) = y at hy
      rw [← hy, map_inv, heZ₂ (θ z)]; simp
    · rintro ⟨w, hxy⟩
      refine ⟨((eZ₁.symm w : G₁), ((θ (eZ₁.symm w) : G₂))⁻¹), ⟨eZ₁.symm w, rfl⟩, Prod.ext ?_ ?_⟩
      · change e₁ (eZ₁.symm w : G₁) = x
        rw [heZ₁, eZ₁.apply_symm_apply]; exact congrArg Prod.fst hxy
      · change e₂ ((θ (eZ₁.symm w) : G₂)⁻¹) = y
        rw [map_inv, heZ₂]; exact congrArg Prod.snd hxy
  exact QuotientGroup.congr _ _ g hmap

/-- Invariance of `Group.CentralProduct` under a left-factor automorphism restricting to `Z₁`. -/
def centralProductMulEquivOfAut {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}
    (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂)
    (θ : Z₁ ≃* Z₂) (α : G₁ ≃* G₁) (α_Z : Z₁ ≃* Z₁)
    (hα : ∀ z : Z₁, α (z : G₁) = (α_Z z : G₁)) :
    Group.CentralProduct hZ₁ hZ₂ θ ≃* Group.CentralProduct hZ₁ hZ₂ (α_Z.symm.trans θ) :=
  centralProductMulEquivOfMulEquiv hZ₁ hZ₂ hZ₁ hZ₂ θ α (MulEquiv.refl G₂)
    α_Z (MulEquiv.refl Z₂) hα (fun _ ↦ rfl)

/-- Invariance of `Group.CentralProduct` under a right-factor automorphism restricting to `Z₂`. -/
def centralProductMulEquivOfAutRight {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}
    (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂)
    (θ : Z₁ ≃* Z₂) (β : G₂ ≃* G₂) (β_Z : Z₂ ≃* Z₂)
    (hβ : ∀ z : Z₂, β (z : G₂) = (β_Z z : G₂)) :
    Group.CentralProduct hZ₁ hZ₂ θ ≃* Group.CentralProduct hZ₁ hZ₂ (θ.trans β_Z) :=
  centralProductMulEquivOfMulEquiv hZ₁ hZ₂ hZ₁ hZ₂ θ (MulEquiv.refl G₁) β
    (MulEquiv.refl Z₁) β_Z (fun _ ↦ rfl) hβ

/-- Symmetry isomorphism $G_1 \circ_\theta G_2 \simeq_* G_2 \circ_{\theta^{-1}} G_1$. -/
def centralProductSymmMulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}
    (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂) (θ : Z₁ ≃* Z₂) :
    Group.CentralProduct hZ₁ hZ₂ θ ≃* Group.CentralProduct hZ₂ hZ₁ θ.symm := by
  let g : G₁ × G₂ ≃* G₂ × G₁ := MulEquiv.prodComm
  have hmap : (Subgroup.centralProductDiag hZ₁ hZ₂ θ).map g.toMonoidHom =
      Subgroup.centralProductDiag hZ₂ hZ₁ θ.symm := by
    ext ⟨y, x⟩
    simp only [Subgroup.mem_map, Subgroup.mem_centralProductDiag_iff, MulEquiv.coe_toMonoidHom,
      MulEquiv.coe_prodComm, g]
    refine ⟨?_, ?_⟩
    · rintro ⟨_, ⟨z, rfl⟩, hxy⟩
      refine ⟨(θ z)⁻¹, Prod.ext (by simpa [Subgroup.coe_inv] using congrArg Prod.fst hxy) ?_⟩
      have hx := congrArg Prod.snd hxy
      simp only [Prod.snd_swap, map_inv, MulEquiv.symm_apply_apply, Subgroup.coe_inv,
          inv_inv] at hx ⊢
      exact hx
    · rintro ⟨w, hxy⟩
      refine ⟨((θ.symm w⁻¹ : G₁), ((θ (θ.symm w⁻¹) : G₂))⁻¹), ⟨θ.symm w⁻¹, rfl⟩, Prod.ext ?_ ?_⟩
      · simp only [Prod.fst_swap, MulEquiv.apply_symm_apply, Subgroup.coe_inv, inv_inv]
        exact congrArg Prod.fst hxy
      · simp only [Prod.snd_swap, map_inv]; exact congrArg Prod.snd hxy
  exact QuotientGroup.congr _ _ g hmap

/-- Any two group isomorphisms into a group of order $2$ are equal. -/
theorem mulEquiv_eq_of_natCard_eq_two {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    (h₂ : Nat.card H₂ = 2) (θ₁ θ₂ : H₁ ≃* H₂) : θ₁ = θ₂ := by
  have : Finite H₂ := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype H₂ := Fintype.ofFinite H₂
  ext x
  rcases eq_or_ne x 1 with rfl | hx
  · simp
  · have h1 : θ₁ x ≠ 1 := (map_ne_one_iff θ₁ θ₁.injective).mpr hx
    have h2 : θ₂ x ≠ 1 := (map_ne_one_iff θ₂ θ₂.injective).mpr hx
    have hall : ∀ y : H₂, y = 1 ∨ y = θ₁ x := by
      intro y; by_contra hy; push Not at hy
      have hinj : Function.Injective ![1, θ₁ x, y] := by
        intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
      have hle := Fintype.card_le_of_injective _ hinj
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, h₂] at hle; omega
    exact ((hall (θ₂ x)).resolve_left h2).symm

/-- Canonical restriction of a group isomorphism $G_1 \simeq_* G_2$ to their centers. -/
@[expose] noncomputable def centerRestrictionMulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) : ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂) :=
  (Subgroup.equivMapOfInjective (Subgroup.center G₁) e.toMonoidHom e.injective).trans
    (MulEquiv.subgroupCongr (by
      ext y; rw [Subgroup.mem_map]
      refine ⟨?_, fun hy ↦ ⟨e.symm y, Subgroup.mem_center_iff.mpr fun a ↦
        e.injective (by simpa using Subgroup.mem_center_iff.mp hy (e a)), e.apply_symm_apply y⟩⟩
      rintro ⟨x, hx, rfl⟩; refine Subgroup.mem_center_iff.mpr fun b ↦ ?_
      calc b * e x = e (e.symm b * x) := by simp
        _ = e (x * e.symm b) := by rw [Subgroup.mem_center_iff.mp hx]
        _ = e x * b := by simp))

@[simp] theorem centerRestrictionMulEquiv_apply {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    (e : G₁ ≃* G₂) (z : Subgroup.center G₁) :
    (centerRestrictionMulEquiv e z : G₂) = e z.1 := rfl

lemma heisenberg_center_xy (p : ℕ) [Fact p.Prime]
    (z : Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) : z.1.x = 0 ∧ z.1.y = 0 := by
  have hu := congrArg TauCeti.HeisenbergGroup.z
    (Subgroup.mem_center_iff.mp z.2 (TauCeti.HeisenbergGroup.genU p))
  have hv := congrArg TauCeti.HeisenbergGroup.z
    (Subgroup.mem_center_iff.mp z.2 (TauCeti.HeisenbergGroup.genV p))
  simp only [TauCeti.HeisenbergGroup.mul_z, TauCeti.HeisenbergGroup.genU_x,
    TauCeti.HeisenbergGroup.genU_y, TauCeti.HeisenbergGroup.genU_z,
    TauCeti.HeisenbergGroup.genV_x, TauCeti.HeisenbergGroup.genV_y,
    TauCeti.HeisenbergGroup.genV_z, mul_one, mul_zero, zero_mul, one_mul, zero_add, add_zero]
    at hu hv
  exact ⟨add_left_cancel (a := z.1.z) (hu.symm.trans (add_zero _).symm),
    add_left_cancel (a := z.1.z) (hv.trans (add_zero _).symm)⟩

lemma heisenberg_genW_mem_center (p : ℕ) [Fact p.Prime] :
    TauCeti.HeisenbergGroup.genW p ∈ Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)) := by
  rw [Subgroup.mem_center_iff]; intro a; ext <;> simp [add_comm]

/-- Every automorphism of the center of `TauCeti.HeisenbergGroup (ZMod p)` extends to an
automorphism of `TauCeti.HeisenbergGroup (ZMod p)`. -/
noncomputable def extendCenterAutHeisenberg (p : ℕ) [Fact p.Prime]
    (α_Z : ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) ≃*
      ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)))) :
    TauCeti.HeisenbergGroup (ZMod p) ≃* TauCeti.HeisenbergGroup (ZMod p) := by
  set w₁ := α_Z ⟨TauCeti.HeisenbergGroup.genW p, heisenberg_genW_mem_center p⟩
  set c : ZMod p := w₁.1.z
  have hc0 : c ≠ 0 := fun hc ↦ by
    have hw1 : w₁ = 1 := Subtype.ext <| by
      ext <;> [exact (heisenberg_center_xy p w₁).1; exact (heisenberg_center_xy p w₁).2; exact hc]
    exact one_ne_zero (congrArg (fun z : Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)) ↦
      z.1.z) (α_Z.injective (hw1.trans (map_one α_Z).symm)))
  exact
    { toFun := fun a ↦ ⟨a.x, c * a.y, c * a.z⟩
      invFun := fun a ↦ ⟨a.x, c⁻¹ * a.y, c⁻¹ * a.z⟩
      left_inv := fun a ↦ by ext <;> simp [inv_mul_cancel_left₀ hc0]
      right_inv := fun a ↦ by ext <;> simp [mul_inv_cancel_left₀ hc0]
      map_mul' := fun a b ↦ by
        ext <;> [simp; (simp; ring); (simp only [TauCeti.HeisenbergGroup.mul_z]; ring)] }

/-- `extendCenterAutHeisenberg p α_Z` restricts to `α_Z` on the center of
`TauCeti.HeisenbergGroup (ZMod p)`. -/
theorem extendCenterAutHeisenberg_spec (p : ℕ) [Fact p.Prime]
    (α_Z : ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) ≃*
      ↥(Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))))
    (z : Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) :
    extendCenterAutHeisenberg p α_Z (z : TauCeti.HeisenbergGroup (ZMod p)) =
      (α_Z z : TauCeti.HeisenbergGroup (ZMod p)) := by
  have hz_eq : z = (⟨TauCeti.HeisenbergGroup.genW p, heisenberg_genW_mem_center p⟩ :
      Subgroup.center (TauCeti.HeisenbergGroup (ZMod p))) ^ z.1.z.val := Subtype.ext <| by
    rw [Subgroup.coe_pow, TauCeti.HeisenbergGroup.pow_eq]
    ext <;> simp [(heisenberg_center_xy p z).1, (heisenberg_center_xy p z).2, nsmul_eq_mul]
  have hαz : (α_Z z : TauCeti.HeisenbergGroup (ZMod p)) =
      ((α_Z ⟨TauCeti.HeisenbergGroup.genW p, heisenberg_genW_mem_center p⟩).1) ^ z.1.z.val := by
    conv_lhs => rw [hz_eq, map_pow, Subgroup.coe_pow]
  rw [hαz, TauCeti.HeisenbergGroup.pow_eq]
  ext
  · simp [extendCenterAutHeisenberg, (heisenberg_center_xy p z).1,
      (heisenberg_center_xy p (α_Z ⟨TauCeti.HeisenbergGroup.genW p,
          heisenberg_genW_mem_center p⟩)).1]
  · simp [extendCenterAutHeisenberg, (heisenberg_center_xy p z).2,
      (heisenberg_center_xy p (α_Z ⟨TauCeti.HeisenbergGroup.genW p,
          heisenberg_genW_mem_center p⟩)).2]
  · simp [extendCenterAutHeisenberg,
      (heisenberg_center_xy p (α_Z ⟨TauCeti.HeisenbergGroup.genW p,
          heisenberg_genW_mem_center p⟩)).1,
      nsmul_eq_mul, mul_comm]

/-- The left canonical embedding maps `Subgroup.center G₁` into `Subgroup.center`. -/
theorem inl_mem_center_of_mem_center {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}
    (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂) (θ : Z₁ ≃* Z₂)
    {z : G₁} (hz : z ∈ Subgroup.center G₁) :
    Group.CentralProduct.inl hZ₁ hZ₂ θ z ∈ Subgroup.center (Group.CentralProduct hZ₁ hZ₂ θ) := by
  rw [Subgroup.mem_center_iff]; intro q
  obtain ⟨⟨g₁, g₂⟩, rfl⟩ := Group.CentralProduct.mkHom_surjective hZ₁ hZ₂ θ q
  rw [Group.CentralProduct.inl_apply, ← map_mul, ← map_mul]
  congr 1; ext <;> [exact Subgroup.mem_center_iff.mp hz g₁; simp]

/-- The right canonical embedding maps `Subgroup.center G₂` into `Subgroup.center`. -/
theorem inr_mem_center_of_mem_center {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}
    (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂) (θ : Z₁ ≃* Z₂)
    {z : G₂} (hz : z ∈ Subgroup.center G₂) :
    Group.CentralProduct.inr hZ₁ hZ₂ θ z ∈ Subgroup.center (Group.CentralProduct hZ₁ hZ₂ θ) := by
  rw [Subgroup.mem_center_iff]; intro q
  obtain ⟨⟨g₁, g₂⟩, rfl⟩ := Group.CentralProduct.mkHom_surjective hZ₁ hZ₂ θ q
  rw [Group.CentralProduct.inr_apply, ← map_mul, ← map_mul]
  congr 1; ext <;> [simp; exact Subgroup.mem_center_iff.mp hz g₂]

lemma mkHom_eq_inl_mul_inr {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}
    (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂) (θ : Z₁ ≃* Z₂)
    (a : G₁) (b : G₂) :
    Group.CentralProduct.mkHom hZ₁ hZ₂ θ (a, b) =
      Group.CentralProduct.inl hZ₁ hZ₂ θ a * Group.CentralProduct.inr hZ₁ hZ₂ θ b := by
  rw [Group.CentralProduct.inl_apply, Group.CentralProduct.inr_apply, ← map_mul,
    Prod.mk_mul_mk, mul_one, one_mul]

/-- Universal homomorphism out of `Group.CentralProduct hZ₁ hZ₂ θ` induced by commuting
homomorphisms `φ₁ : G₁ →* H` and `φ₂ : G₂ →* H` agreeing via `θ`. -/
@[expose] def centralProductLiftHom {G₁ G₂ H : Type*} [Group G₁] [Group G₂] [Group H]
    {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}
    (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂) (θ : Z₁ ≃* Z₂)
    (φ₁ : G₁ →* H) (φ₂ : G₂ →* H)
    (hcomm : ∀ (a : G₁) (b : G₂), Commute (φ₁ a) (φ₂ b))
    (hagree : ∀ z : Z₁, φ₁ (z : G₁) = φ₂ (θ z : G₂)) :
    Group.CentralProduct hZ₁ hZ₂ θ →* H :=
  QuotientGroup.lift _
    { toFun := fun q ↦ φ₁ q.1 * φ₂ q.2
      map_one' := by simp
      map_mul' := fun a b ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul]
        calc φ₁ a.1 * φ₁ b.1 * (φ₂ a.2 * φ₂ b.2)
            = φ₁ a.1 * (φ₁ b.1 * φ₂ a.2) * φ₂ b.2 := by simp only [mul_assoc]
          _ = φ₁ a.1 * (φ₂ a.2 * φ₁ b.1) * φ₂ b.2 := by rw [(hcomm b.1 a.2).eq]
          _ = φ₁ a.1 * φ₂ a.2 * (φ₁ b.1 * φ₂ b.2) := by simp only [mul_assoc] }
    (by
      rintro _ h; obtain ⟨z, rfl⟩ := Subgroup.mem_centralProductDiag_iff.mp h
      rw [MonoidHom.mem_ker]; change φ₁ (z : G₁) * φ₂ ((θ z : Z₂) : G₂)⁻¹ = 1
      rw [map_inv, hagree z, mul_inv_cancel])

theorem centralProductLiftHom_inl {G₁ G₂ H : Type*} [Group G₁] [Group G₂] [Group H]
    {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}
    (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂) (θ : Z₁ ≃* Z₂)
    (φ₁ : G₁ →* H) (φ₂ : G₂ →* H)
    (hcomm : ∀ (a : G₁) (b : G₂), Commute (φ₁ a) (φ₂ b))
    (hagree : ∀ z : Z₁, φ₁ (z : G₁) = φ₂ (θ z : G₂)) (a : G₁) :
    centralProductLiftHom hZ₁ hZ₂ θ φ₁ φ₂ hcomm hagree
      (Group.CentralProduct.inl hZ₁ hZ₂ θ a) = φ₁ a := by
  rw [Group.CentralProduct.inl_apply, centralProductLiftHom, Group.CentralProduct.mkHom_def]
  exact (QuotientGroup.lift_mk' _ _ (a, 1)).trans (by simp)

theorem centralProductLiftHom_inr {G₁ G₂ H : Type*} [Group G₁] [Group G₂] [Group H]
    {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}
    (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂) (θ : Z₁ ≃* Z₂)
    (φ₁ : G₁ →* H) (φ₂ : G₂ →* H)
    (hcomm : ∀ (a : G₁) (b : G₂), Commute (φ₁ a) (φ₂ b))
    (hagree : ∀ z : Z₁, φ₁ (z : G₁) = φ₂ (θ z : G₂)) (b : G₂) :
    centralProductLiftHom hZ₁ hZ₂ θ φ₁ φ₂ hcomm hagree
      (Group.CentralProduct.inr hZ₁ hZ₂ θ b) = φ₂ b := by
  rw [Group.CentralProduct.inr_apply, centralProductLiftHom, Group.CentralProduct.mkHom_def]
  exact (QuotientGroup.lift_mk' _ _ (1, b)).trans (by simp)

/-- Construct `Group.CentralProduct hZ₁ hZ₂ θ ≃* Group.CentralProduct hW₁ hW₂ η` from
mutually inverse homomorphisms on generators `inl` and `inr`. -/
def centralProductMulEquivOfLift {G₁ G₂ H₁ H₂ : Type*} [Group G₁] [Group G₂]
    [Group H₁] [Group H₂] {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}
    {W₁ : Subgroup H₁} {W₂ : Subgroup H₂}
    (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂) (θ : Z₁ ≃* Z₂)
    (hW₁ : W₁ ≤ Subgroup.center H₁) (hW₂ : W₂ ≤ Subgroup.center H₂) (η : W₁ ≃* W₂)
    (toR : Group.CentralProduct hZ₁ hZ₂ θ →* Group.CentralProduct hW₁ hW₂ η)
    (toL : Group.CentralProduct hW₁ hW₂ η →* Group.CentralProduct hZ₁ hZ₂ θ)
    (hL₁ : ∀ a : G₁, toL (toR (Group.CentralProduct.inl hZ₁ hZ₂ θ a)) =
      Group.CentralProduct.inl hZ₁ hZ₂ θ a)
    (hL₂ : ∀ b : G₂, toL (toR (Group.CentralProduct.inr hZ₁ hZ₂ θ b)) =
      Group.CentralProduct.inr hZ₁ hZ₂ θ b)
    (hR₁ : ∀ a : H₁, toR (toL (Group.CentralProduct.inl hW₁ hW₂ η a)) =
      Group.CentralProduct.inl hW₁ hW₂ η a)
    (hR₂ : ∀ b : H₂, toR (toL (Group.CentralProduct.inr hW₁ hW₂ η b)) =
      Group.CentralProduct.inr hW₁ hW₂ η b) :
    Group.CentralProduct hZ₁ hZ₂ θ ≃* Group.CentralProduct hW₁ hW₂ η where
  toFun := toR
  invFun := toL
  left_inv q := by
    obtain ⟨⟨a, b⟩, rfl⟩ := Group.CentralProduct.mkHom_surjective hZ₁ hZ₂ θ q
    rw [mkHom_eq_inl_mul_inr, map_mul, map_mul, hL₁, hL₂]
  right_inv q := by
    obtain ⟨⟨a, b⟩, rfl⟩ := Group.CentralProduct.mkHom_surjective hW₁ hW₂ η q
    rw [mkHom_eq_inl_mul_inr, map_mul, map_mul, hR₁, hR₂]
  map_mul' := toR.map_mul'

/-- Associativity isomorphism $(G_1 \circ_{\theta_{12}} G_2) \circ G_3 \simeq_*
G_1 \circ (G_2 \circ_{\theta_{23}} G_3)$ for central products. -/
noncomputable def centralProductAssocMulEquiv {G₁ G₂ G₃ : Type*} [Group G₁] [Group G₂]
    [Group G₃] {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂} {Z₃ : Subgroup G₃}
    (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂)
    (hZ₃ : Z₃ ≤ Subgroup.center G₃) (θ₁₂ : Z₁ ≃* Z₂) (θ₂₃ : Z₂ ≃* Z₃) :
    Group.CentralProduct
      (show Z₂.map (Group.CentralProduct.inr hZ₁ hZ₂ θ₁₂) ≤
          Subgroup.center (Group.CentralProduct hZ₁ hZ₂ θ₁₂) by
        rintro _ ⟨z₂, hz₂, rfl⟩; exact inr_mem_center_of_mem_center hZ₁ hZ₂ θ₁₂ (hZ₂ hz₂))
      hZ₃
      ((Subgroup.equivMapOfInjective Z₂ _
          (Group.CentralProduct.inr_injective hZ₁ hZ₂ θ₁₂)).symm.trans θ₂₃) ≃*
    Group.CentralProduct
      hZ₁
      (show Z₂.map (Group.CentralProduct.inl hZ₂ hZ₃ θ₂₃) ≤
          Subgroup.center (Group.CentralProduct hZ₂ hZ₃ θ₂₃) by
        rintro _ ⟨z₂, hz₂, rfl⟩; exact inl_mem_center_of_mem_center hZ₂ hZ₃ θ₂₃ (hZ₂ hz₂))
      (θ₁₂.trans
        (Subgroup.equivMapOfInjective Z₂ _ (Group.CentralProduct.inl_injective hZ₂ hZ₃ θ₂₃))) := by
  have hZ₂_12 : Z₂.map (Group.CentralProduct.inr hZ₁ hZ₂ θ₁₂) ≤
      Subgroup.center (Group.CentralProduct hZ₁ hZ₂ θ₁₂) := by
    rintro _ ⟨z₂, hz₂, rfl⟩; exact inr_mem_center_of_mem_center hZ₁ hZ₂ θ₁₂ (hZ₂ hz₂)
  have hZ₂_23 : Z₂.map (Group.CentralProduct.inl hZ₂ hZ₃ θ₂₃) ≤
      Subgroup.center (Group.CentralProduct hZ₂ hZ₃ θ₂₃) := by
    rintro _ ⟨z₂, hz₂, rfl⟩; exact inl_mem_center_of_mem_center hZ₂ hZ₃ θ₂₃ (hZ₂ hz₂)
  let θL := (Subgroup.equivMapOfInjective Z₂ _
    (Group.CentralProduct.inr_injective hZ₁ hZ₂ θ₁₂)).symm.trans θ₂₃
  let θR := θ₁₂.trans
    (Subgroup.equivMapOfInjective Z₂ _ (Group.CentralProduct.inl_injective hZ₂ hZ₃ θ₂₃))
  let g₁₂ : Group.CentralProduct hZ₁ hZ₂ θ₁₂ →* Group.CentralProduct hZ₁ hZ₂_23 θR :=
    centralProductLiftHom hZ₁ hZ₂ θ₁₂ (Group.CentralProduct.inl hZ₁ hZ₂_23 θR)
      ((Group.CentralProduct.inr hZ₁ hZ₂_23 θR).comp (Group.CentralProduct.inl hZ₂ hZ₃ θ₂₃))
      (fun a b ↦ Group.CentralProduct.commute_inl_inr hZ₁ hZ₂_23 θR a _)
      (fun z₁ ↦ by rw [Group.CentralProduct.inl_coe_eq_inr_theta]; dsimp only [θR]; rfl)
  let toR : Group.CentralProduct hZ₂_12 hZ₃ θL →* Group.CentralProduct hZ₁ hZ₂_23 θR :=
    centralProductLiftHom hZ₂_12 hZ₃ θL g₁₂
      ((Group.CentralProduct.inr hZ₁ hZ₂_23 θR).comp (Group.CentralProduct.inr hZ₂ hZ₃ θ₂₃))
      (fun x c ↦ by
        obtain ⟨⟨a, b⟩, rfl⟩ := Group.CentralProduct.mkHom_surjective hZ₁ hZ₂ θ₁₂ x
        rw [mkHom_eq_inl_mul_inr, map_mul]; dsimp only [g₁₂]
        rw [centralProductLiftHom_inl, centralProductLiftHom_inr]
        exact (Group.CentralProduct.commute_inl_inr hZ₁ hZ₂_23 θR a _).mul_left
          ((Group.CentralProduct.commute_inl_inr hZ₂ hZ₃ θ₂₃ b c).map
            (Group.CentralProduct.inr hZ₁ hZ₂_23 θR)))
      (fun ⟨w, z₂, hz₂, hw⟩ ↦ by
        have hw_eq : (⟨w, ⟨z₂, hz₂, hw⟩⟩ : Z₂.map (Group.CentralProduct.inr hZ₁ hZ₂ θ₁₂)) =
            Subgroup.equivMapOfInjective Z₂ _ (Group.CentralProduct.inr_injective hZ₁ hZ₂ θ₁₂)
              ⟨z₂, hz₂⟩ := Subtype.ext hw.symm
        have hθL : θL ⟨w, ⟨z₂, hz₂, hw⟩⟩ = θ₂₃ ⟨z₂, hz₂⟩ := by simp [θL, hw_eq]
        simp only [hθL]; change g₁₂ w = _; dsimp only [g₁₂]
        rw [← hw, centralProductLiftHom_inr, MonoidHom.comp_apply,
          Group.CentralProduct.inl_coe_eq_inr_theta hZ₂ hZ₃ θ₂₃ ⟨z₂, hz₂⟩]; rfl)
  let g₂₃ : Group.CentralProduct hZ₂ hZ₃ θ₂₃ →* Group.CentralProduct hZ₂_12 hZ₃ θL :=
    centralProductLiftHom hZ₂ hZ₃ θ₂₃
      ((Group.CentralProduct.inl hZ₂_12 hZ₃ θL).comp (Group.CentralProduct.inr hZ₁ hZ₂ θ₁₂))
      (Group.CentralProduct.inr hZ₂_12 hZ₃ θL)
      (fun b c ↦ Group.CentralProduct.commute_inl_inr hZ₂_12 hZ₃ θL _ c)
      (fun z₂ ↦ by
        let w : Z₂.map (Group.CentralProduct.inr hZ₁ hZ₂ θ₁₂) :=
          Subgroup.equivMapOfInjective Z₂ _ (Group.CentralProduct.inr_injective hZ₁ hZ₂ θ₁₂) z₂
        have hw : (w : Group.CentralProduct hZ₁ hZ₂ θ₁₂) =
            Group.CentralProduct.inr hZ₁ hZ₂ θ₁₂ z₂ := rfl
        have hθL : θL w = θ₂₃ z₂ := by simp [θL, w]
        rw [MonoidHom.comp_apply, ← hw,
          Group.CentralProduct.inl_coe_eq_inr_theta hZ₂_12 hZ₃ θL w, hθL])
  let toL : Group.CentralProduct hZ₁ hZ₂_23 θR →* Group.CentralProduct hZ₂_12 hZ₃ θL :=
    centralProductLiftHom hZ₁ hZ₂_23 θR
      ((Group.CentralProduct.inl hZ₂_12 hZ₃ θL).comp (Group.CentralProduct.inl hZ₁ hZ₂ θ₁₂)) g₂₃
      (fun a y ↦ by
        obtain ⟨⟨b, c⟩, rfl⟩ := Group.CentralProduct.mkHom_surjective hZ₂ hZ₃ θ₂₃ y
        rw [mkHom_eq_inl_mul_inr, map_mul]; dsimp only [g₂₃]
        rw [centralProductLiftHom_inl, centralProductLiftHom_inr]
        exact Commute.mul_right
          ((Group.CentralProduct.commute_inl_inr hZ₁ hZ₂ θ₁₂ a b).map
            (Group.CentralProduct.inl hZ₂_12 hZ₃ θL))
          (Group.CentralProduct.commute_inl_inr hZ₂_12 hZ₃ θL _ c))
      (fun z₁ ↦ by
        have h12 := Group.CentralProduct.inl_coe_eq_inr_theta hZ₁ hZ₂ θ₁₂ z₁
        have hθR : (θR z₁ : Group.CentralProduct hZ₂ hZ₃ θ₂₃) =
            Group.CentralProduct.inl hZ₂ hZ₃ θ₂₃ (θ₁₂ z₁) := rfl
        rw [MonoidHom.comp_apply, h12, hθR]; dsimp only [g₂₃]; rw [centralProductLiftHom_inl]; rfl)
  refine centralProductMulEquivOfLift hZ₂_12 hZ₃ θL hZ₁ hZ₂_23 θR toR toL ?_ ?_ ?_ ?_
  · intro x; obtain ⟨⟨a, b⟩, rfl⟩ := Group.CentralProduct.mkHom_surjective hZ₁ hZ₂ θ₁₂ x
    rw [mkHom_eq_inl_mul_inr, map_mul, map_mul toR]; dsimp only [toR]
    rw [centralProductLiftHom_inl (hZ₁ := hZ₂_12), centralProductLiftHom_inl (hZ₁ := hZ₂_12)]
    dsimp only [g₁₂]; rw [centralProductLiftHom_inl, centralProductLiftHom_inr]
    rw [map_mul toL]; dsimp only [toL]; simp only [MonoidHom.comp_apply]
    rw [centralProductLiftHom_inl (hZ₁ := hZ₁), centralProductLiftHom_inr (hZ₁ := hZ₁)]
    dsimp only [g₂₃]; rw [centralProductLiftHom_inl]; simp only [MonoidHom.comp_apply]
  · intro c; dsimp only [toR, toL, g₂₃]; simp only [centralProductLiftHom_inr, MonoidHom.comp_apply]
  · intro a; dsimp only [toR, toL, g₁₂]; simp only [centralProductLiftHom_inl, MonoidHom.comp_apply]
  · intro y; obtain ⟨⟨b, c⟩, rfl⟩ := Group.CentralProduct.mkHom_surjective hZ₂ hZ₃ θ₂₃ y
    rw [mkHom_eq_inl_mul_inr, map_mul, map_mul toL]; dsimp only [toL]
    rw [centralProductLiftHom_inr (hZ₁ := hZ₁) (hZ₂ := hZ₂_23),
      centralProductLiftHom_inr (hZ₁ := hZ₁) (hZ₂ := hZ₂_23)]
    dsimp only [g₂₃]; rw [centralProductLiftHom_inl, centralProductLiftHom_inr]
    simp only [MonoidHom.comp_apply]
    rw [map_mul toR]; dsimp only [toR]; rw [centralProductLiftHom_inl, centralProductLiftHom_inr]
    dsimp only [g₁₂]; rw [centralProductLiftHom_inr]; simp only [MonoidHom.comp_apply]

/-- Transport a central product along an equality of identifying isomorphisms
$\theta_1 = \theta_2$. -/
def centralProductMulEquivOfThetaEq {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}
    (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂)
    {θ₁ θ₂ : Z₁ ≃* Z₂} (hθ : θ₁ = θ₂) :
    Group.CentralProduct hZ₁ hZ₂ θ₁ ≃* Group.CentralProduct hZ₁ hZ₂ θ₂ :=
  hθ ▸ MulEquiv.refl _

/-- Two finite subgroups $H \le K$ of equal cardinality are equal. -/
theorem subgroup_eq_of_le_of_natCard_eq {G : Type*} [Group G] [Finite G]
    {H K : Subgroup G} (hle : H ≤ K) (hcard : Nat.card H = Nat.card K) : H = K :=
  Subgroup.eq_of_le_of_card_ge hle hcard.ge

/-- When `Z₂'` has order $2$, transport `Group.CentralProduct` along arbitrary factor
isomorphisms `e₁, e₂` to any target identifying isomorphism `θ' : Z₁' ≃* Z₂'`. -/
noncomputable def centralProductMulEquivOfMulEquivOfOrderTwo
    {G₁ G₂ G₁' G₂' : Type*} [Group G₁] [Group G₂] [Group G₁'] [Group G₂']
    {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂} {Z₁' : Subgroup G₁'} {Z₂' : Subgroup G₂'}
    (h2 : Nat.card Z₂' = 2)
    (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂)
    (hZ₁' : Z₁' ≤ Subgroup.center G₁') (hZ₂' : Z₂' ≤ Subgroup.center G₂')
    (θ : Z₁ ≃* Z₂) (θ' : Z₁' ≃* Z₂') (e₁ : G₁ ≃* G₁') (e₂ : G₂ ≃* G₂')
    (eZ₁ : Z₁ ≃* Z₁') (eZ₂ : Z₂ ≃* Z₂')
    (heZ₁ : ∀ z : Z₁, e₁ (z : G₁) = (eZ₁ z : G₁'))
    (heZ₂ : ∀ z : Z₂, e₂ (z : G₂) = (eZ₂ z : G₂')) :
    Group.CentralProduct hZ₁ hZ₂ θ ≃* Group.CentralProduct hZ₁' hZ₂' θ' :=
  (centralProductMulEquivOfMulEquiv hZ₁ hZ₂ hZ₁' hZ₂' θ e₁ e₂ eZ₁ eZ₂ heZ₁ heZ₂).trans
    (centralProductMulEquivOfThetaEq hZ₁' hZ₂' (mulEquiv_eq_of_natCard_eq_two h2 _ θ'))

/-- When both `Z(G₂)` and `Z(G₁ ∘_θ G₂)` have cardinality $2$, the image of `Z(G₂)` under
`inr` equals `Z(G₁ ∘_θ G₂)`. -/
theorem map_inr_center_eq_center_of_natCard_eq {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂]
    (θ : ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂))
    (h2 : Nat.card ↥(Subgroup.center G₂) = 2)
    (h12 : Nat.card ↥(Subgroup.center
      (Group.CentralProduct (le_refl (Subgroup.center G₁)) (le_refl (Subgroup.center G₂)) θ)) = 2) :
    (Subgroup.center G₂).map
        (Group.CentralProduct.inr (le_refl (Subgroup.center G₁)) (le_refl (Subgroup.center G₂)) θ) =
      Subgroup.center
        (Group.CentralProduct (le_refl (Subgroup.center G₁)) (le_refl (Subgroup.center G₂)) θ) := by
  refine subgroup_eq_of_le_of_natCard_eq ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩; exact inr_mem_center_of_mem_center _ _ θ hz
  · exact (Nat.card_congr (Subgroup.equivMapOfInjective _ _
      (Group.CentralProduct.inr_injective _ _ θ)).symm.toEquiv).trans (h2.trans h12.symm)

/-- When both `Z(G₁)` and `Z(G₁ ∘_θ G₂)` have cardinality $2$, the image of `Z(G₁)` under
`inl` equals `Z(G₁ ∘_θ G₂)`. -/
theorem map_inl_center_eq_center_of_natCard_eq {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂]
    (θ : ↥(Subgroup.center G₁) ≃* ↥(Subgroup.center G₂))
    (h1 : Nat.card ↥(Subgroup.center G₁) = 2)
    (h12 : Nat.card ↥(Subgroup.center
      (Group.CentralProduct (le_refl (Subgroup.center G₁)) (le_refl (Subgroup.center G₂)) θ)) = 2) :
    (Subgroup.center G₁).map
        (Group.CentralProduct.inl (le_refl (Subgroup.center G₁)) (le_refl (Subgroup.center G₂)) θ) =
      Subgroup.center
        (Group.CentralProduct (le_refl (Subgroup.center G₁)) (le_refl (Subgroup.center G₂)) θ) := by
  refine subgroup_eq_of_le_of_natCard_eq ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩; exact inl_mem_center_of_mem_center _ _ θ hz
  · exact (Nat.card_congr (Subgroup.equivMapOfInjective _ _
      (Group.CentralProduct.inl_injective _ _ θ)).symm.toEquiv).trans (h1.trans h12.symm)

lemma natCard_eq_of_equiv {α β : Type*} (e : α ≃ β) : Nat.card α = Nat.card β :=
  Nat.card_congr e

private lemma map_inl_center_eq_center_of_prime {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] {p : ℕ}
    {Z₂ : Subgroup G₂} (hZ₂ : Z₂ ≤ Subgroup.center G₂) (θ : ↥(Subgroup.center G₁) ≃* Z₂)
    (h1 : Nat.card ↥(Subgroup.center G₁) = p)
    (h12 : Nat.card ↥(Subgroup.center
      (Group.CentralProduct (le_refl (Subgroup.center G₁)) hZ₂ θ)) = p) :
    (Subgroup.center G₁).map (Group.CentralProduct.inl (le_refl (Subgroup.center G₁)) hZ₂ θ) =
      Subgroup.center (Group.CentralProduct (le_refl (Subgroup.center G₁)) hZ₂ θ) := by
  refine subgroup_eq_of_le_of_natCard_eq ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩; exact inl_mem_center_of_mem_center _ hZ₂ θ hz
  · exact (natCard_eq_of_equiv (Subgroup.equivMapOfInjective _ _
      (Group.CentralProduct.inl_injective _ _ θ)).symm.toEquiv).trans (h1.trans h12.symm)

private lemma map_inr_center_eq_center_of_prime {G₁ G₂ : Type*} [Group G₁] [Group G₂]
    [Finite G₁] [Finite G₂] {p : ℕ}
    {Z₁ : Subgroup G₁} (hZ₁ : Z₁ ≤ Subgroup.center G₁) (θ : Z₁ ≃* ↥(Subgroup.center G₂))
    (h2 : Nat.card ↥(Subgroup.center G₂) = p)
    (h12 : Nat.card ↥(Subgroup.center
      (Group.CentralProduct hZ₁ (le_refl (Subgroup.center G₂)) θ)) = p) :
    (Subgroup.center G₂).map (Group.CentralProduct.inr hZ₁ (le_refl (Subgroup.center G₂)) θ) =
      Subgroup.center (Group.CentralProduct hZ₁ (le_refl (Subgroup.center G₂)) θ) := by
  refine subgroup_eq_of_le_of_natCard_eq ?_ ?_
  · rintro _ ⟨z, hz, rfl⟩; exact inr_mem_center_of_mem_center _ _ θ hz
  · exact (natCard_eq_of_equiv (Subgroup.equivMapOfInjective _ _
      (Group.CentralProduct.inr_injective _ _ θ)).symm.toEquiv).trans (h2.trans h12.symm)

/-- Order-2 specialization of central product associativity transporting the middle center
`Z(G₂)` onto `Z(G₁₂)` on the left and `K₂₃ ≤ Z(G₂₃)` on the right. -/
noncomputable def centralProductAssocOrderTwo
    {G₁ G₂ G₃ G₁₂ G₂₃ : Type*} [Group G₁] [Group G₂] [Group G₃] [Group G₁₂] [Group G₂₃]
    [Finite G₁] [Finite G₂]
    {Z₁ : Subgroup G₁} {Z₃ : Subgroup G₃} {K₂₃ : Subgroup G₂₃}
    (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₃ : Z₃ ≤ Subgroup.center G₃)
    (hK₂₃ : K₂₃ ≤ Subgroup.center G₂₃)
    (h2_Z₂ : Nat.card ↥(Subgroup.center G₂) = 2) (h2_Z₃ : Nat.card Z₃ = 2)
    (h2_G₁₂ : Nat.card ↥(Subgroup.center G₁₂) = 2) (h2_K₂₃ : Nat.card K₂₃ = 2)
    (θ₁₂ : Z₁ ≃* ↥(Subgroup.center G₂)) (θ₂₃ : ↥(Subgroup.center G₂) ≃* Z₃)
    (θL' : ↥(Subgroup.center G₁₂) ≃* Z₃) (θR' : Z₁ ≃* K₂₃)
    (eL : G₁₂ ≃* Group.CentralProduct hZ₁ (le_refl (Subgroup.center G₂)) θ₁₂)
    (eR : Group.CentralProduct (le_refl (Subgroup.center G₂)) hZ₃ θ₂₃ ≃* G₂₃)
    (hmapR : ((Subgroup.center G₂).map
        (Group.CentralProduct.inl (le_refl _) hZ₃ θ₂₃)).map eR.toMonoidHom = K₂₃) :
    Group.CentralProduct (le_refl (Subgroup.center G₁₂)) hZ₃ θL' ≃*
      Group.CentralProduct hZ₁ hK₂₃ θR' := by
  have hZ₂_12 : (Subgroup.center G₂).map
      (Group.CentralProduct.inr hZ₁ (le_refl (Subgroup.center G₂)) θ₁₂) ≤
      Subgroup.center (Group.CentralProduct hZ₁ (le_refl (Subgroup.center G₂)) θ₁₂) := by
    rintro _ ⟨z, hz, rfl⟩; exact inr_mem_center_of_mem_center hZ₁ _ θ₁₂ hz
  have hZ₂_12_eq : (Subgroup.center G₂).map
      (Group.CentralProduct.inr hZ₁ (le_refl (Subgroup.center G₂)) θ₁₂) =
      Subgroup.center (Group.CentralProduct hZ₁ (le_refl (Subgroup.center G₂)) θ₁₂) :=
    subgroup_eq_of_le_of_natCard_eq hZ₂_12 <|
      (natCard_eq_of_equiv ((Subgroup.center G₂).equivMapOfInjective _
        (Group.CentralProduct.inr_injective hZ₁ _ θ₁₂)).symm.toEquiv).trans
        (h2_Z₂.trans ((natCard_eq_of_equiv (centerRestrictionMulEquiv eL).symm.toEquiv).trans
          h2_G₁₂).symm)
  have hZ₂_23 : (Subgroup.center G₂).map (Group.CentralProduct.inl (le_refl _) hZ₃ θ₂₃) ≤
      Subgroup.center (Group.CentralProduct (le_refl _) hZ₃ θ₂₃) := by
    rintro _ ⟨z, hz, rfl⟩; exact inl_mem_center_of_mem_center _ hZ₃ θ₂₃ hz
  let θL_mid :
      ↥((Subgroup.center G₂).map
        (Group.CentralProduct.inr hZ₁ (le_refl (Subgroup.center G₂)) θ₁₂)) ≃* Z₃ :=
    ((Subgroup.center G₂).equivMapOfInjective
      (Group.CentralProduct.inr hZ₁ (le_refl (Subgroup.center G₂)) θ₁₂)
      (Group.CentralProduct.inr_injective hZ₁ (le_refl (Subgroup.center G₂)) θ₁₂)).symm.trans θ₂₃
  let θR_mid : Z₁ ≃* ↥((Subgroup.center G₂).map
      (Group.CentralProduct.inl (le_refl (Subgroup.center G₂)) hZ₃ θ₂₃)) :=
    θ₁₂.trans ((Subgroup.center G₂).equivMapOfInjective
      (Group.CentralProduct.inl (le_refl (Subgroup.center G₂)) hZ₃ θ₂₃)
      (Group.CentralProduct.inl_injective (le_refl (Subgroup.center G₂)) hZ₃ θ₂₃))
  refine (centralProductMulEquivOfMulEquivOfOrderTwo h2_Z₃
    (le_refl (Subgroup.center G₁₂)) hZ₃ hZ₂_12 hZ₃
    θL' θL_mid eL (MulEquiv.refl G₃)
    ((centerRestrictionMulEquiv eL).trans (MulEquiv.subgroupCongr hZ₂_12_eq.symm))
    (MulEquiv.refl _) (fun _ ↦ rfl) (fun _ ↦ rfl)).trans ?_
  refine (centralProductAssocMulEquiv hZ₁ (le_refl (Subgroup.center G₂)) hZ₃ θ₁₂ θ₂₃).trans ?_
  exact centralProductMulEquivOfMulEquivOfOrderTwo h2_K₂₃
    hZ₁ hZ₂_23 hZ₁ hK₂₃ θR_mid θR'
    (MulEquiv.refl G₁) eR (MulEquiv.refl _)
    ((Subgroup.equivMapOfInjective _ eR.toMonoidHom eR.injective).trans
      (MulEquiv.subgroupCongr hmapR))
    (fun _ ↦ rfl) (fun _ ↦ rfl)

end CentralProductInvariance


end Papers.arxiv_2405_04141

end
