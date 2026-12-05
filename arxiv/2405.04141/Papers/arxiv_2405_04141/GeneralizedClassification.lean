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

public import Papers.arxiv_2405_04141.ExtraspecialClassification
public import Papers.arxiv_2405_04141.OddGroupOrders
public import Papers.arxiv_2405_04141.TwoGroupOrders

import PaperLib.GroupTheory.PGroup.Frattini
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.GroupTheory.PGroup

/-!
# Classification of Almost Extraspecial and Generalized Extraspecial $p$-Groups
(`Lemma 2.1(ii)-(iii)` & `Lemma 2.2`)

This module formalizes `Lemma 2.1(ii)`, `Lemma 2.1(iii)`, and `Lemma 2.2` of Mihai-Silviu Lazorec,
*Element orders in extraspecial groups* (`arXiv:2405.04141`,
`main.tex`, lines 115–136).
-/

public section

namespace Papers.arxiv_2405_04141

open Subgroup
open scoped commutatorElement

/-! ### 1. Elementary Abelian Complements and Direct Products -/

section ElemAbelianAndDirectProduct

@[instance_reducible] private def moduleZModOfPowPrime {p : ℕ} [Fact p.Prime]
    {A : Type*} [CommGroup A] (hexp : ∀ a : A, a ^ p = 1) : Module (ZMod p) (Additive A) where
  smul c x := Additive.ofMul ((Additive.toMul x) ^ c.val)
  one_smul x := by
    have hp : p.Prime := Fact.out
    change Additive.ofMul ((Additive.toMul x) ^ (1 : ZMod p).val) = x
    rw [ZMod.val_one'' hp.ne_one, pow_one, ofMul_toMul]
  mul_smul c₁ c₂ x := by
    change Additive.ofMul ((Additive.toMul x) ^ (c₁ * c₂).val) =
      Additive.ofMul (((Additive.toMul x) ^ c₂.val) ^ c₁.val)
    rw [← pow_mul, mul_comm c₂.val c₁.val, ZMod.val_mul]
    have hmod := Nat.div_add_mod (c₁.val * c₂.val) p
    have hexp_mul : (Additive.toMul x) ^ (c₁.val * c₂.val) =
        (Additive.toMul x) ^ ((c₁.val * c₂.val) % p) := by
      conv_lhs => rw [← hmod, pow_add, pow_mul, hexp, one_pow, one_mul]
    rw [← hexp_mul]
  smul_zero c := by
    change Additive.ofMul ((1 : A) ^ c.val) = 0; rw [one_pow, ofMul_one]
  smul_add c x y := by
    change Additive.ofMul ((Additive.toMul x * Additive.toMul y) ^ c.val) =
      Additive.ofMul ((Additive.toMul x) ^ c.val * (Additive.toMul y) ^ c.val)
    rw [mul_pow]
  add_smul c₁ c₂ x := by
    change Additive.ofMul ((Additive.toMul x) ^ (c₁ + c₂).val) =
      Additive.ofMul ((Additive.toMul x) ^ c₁.val * (Additive.toMul x) ^ c₂.val)
    rw [← pow_add, ZMod.val_add]
    have hmod := Nat.div_add_mod (c₁.val + c₂.val) p
    have hexp_add : (Additive.toMul x) ^ (c₁.val + c₂.val) =
        (Additive.toMul x) ^ ((c₁.val + c₂.val) % p) := by
      conv_lhs => rw [← hmod, pow_add, pow_mul, hexp, one_pow, one_mul]
    rw [← hexp_add]
  zero_smul x := by
    change Additive.ofMul ((Additive.toMul x) ^ (0 : ZMod p).val) = 0
    rw [ZMod.val_zero, pow_zero, ofMul_one]

private noncomputable def mulEquivProdOfCommuteOfDisjointSup {G : Type*} [Group G]
    (A B : Subgroup G) (hcomm : ∀ a ∈ A, ∀ b ∈ B, Commute a b)
    (hdisj : A ⊓ B = ⊥) (hsup : A ⊔ B = ⊤) : A × B ≃* G := by
  let φ : A × B →* G :=
    { toFun := fun p ↦ p.1.1 * p.2.1
      map_one' := mul_one 1
      map_mul' := fun p q ↦ by
        change (p.1.1 * q.1.1) * (p.2.1 * q.2.1) = (p.1.1 * p.2.1) * (q.1.1 * q.2.1)
        rw [mul_assoc, ← mul_assoc q.1.1, (hcomm q.1.1 q.1.2 p.2.1 p.2.2).eq, mul_assoc,
          mul_assoc] }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]; rintro ⟨a, b⟩ hab
    change a.1 * b.1 = 1 at hab
    have haB : a.1 ∈ B := (eq_inv_of_mul_eq_one_left hab) ▸ inv_mem b.2
    have ha1 : a.1 = 1 := Subgroup.mem_bot.mp (hdisj ▸ Subgroup.mem_inf.mpr ⟨a.2, haB⟩)
    exact Prod.ext (Subtype.ext ha1) (Subtype.ext (by simpa [ha1] using hab))
  have hsurj : Function.Surjective φ := MonoidHom.range_eq_top.mp <|
    le_antisymm le_top <| hsup ▸ sup_le
      (fun a ha ↦ ⟨(⟨a, ha⟩, 1), by simp [φ]⟩)
      (fun b hb ↦ ⟨(1, ⟨b, hb⟩), by simp [φ]⟩)
  exact MulEquiv.ofBijective φ ⟨hinj, hsurj⟩

private theorem exists_compl_elemAbelianMulEquivPi {p : ℕ} [Fact p.Prime] {A : Type*}
    [CommGroup A] [Finite A] (hexp : ∀ a : A, a ^ p = 1) (D₀ : Subgroup A) :
    ∃ (E : Subgroup A) (k : ℕ),
      D₀ ⊓ E = ⊥ ∧ D₀ ⊔ E = ⊤ ∧ Nonempty (E ≃* (Fin k → Multiplicative (ZMod p))) := by
  let _ := moduleZModOfPowPrime hexp
  let D_sub : Submodule (ZMod p) (Additive A) :=
    { carrier := {x | Additive.toMul x ∈ D₀}
      add_mem' := fun ha hb ↦ D₀.mul_mem ha hb
      zero_mem' := D₀.one_mem
      smul_mem' := fun c _ hx ↦ D₀.pow_mem hx c.val }
  obtain ⟨E_sub, hcompl⟩ := Submodule.exists_isCompl D_sub
  let E : Subgroup A :=
    { carrier := {a | Additive.ofMul a ∈ E_sub}
      mul_mem' := fun ha hb ↦ E_sub.add_mem ha hb
      one_mem' := E_sub.zero_mem
      inv_mem' := fun ha ↦ E_sub.neg_mem ha }
  have hdisj : D₀ ⊓ E = ⊥ := by
    rw [eq_bot_iff]; intro a ha
    have h0 : Additive.ofMul a = 0 :=
      Submodule.disjoint_def.mp hcompl.disjoint (Additive.ofMul a) ha.1 ha.2
    exact Subgroup.mem_bot.mpr (Additive.ofMul.injective h0)
  have hsup : D₀ ⊔ E = ⊤ := by
    rw [eq_top_iff]; intro a _
    have hmem : Additive.ofMul a ∈ D_sub ⊔ E_sub :=
      hcompl.codisjoint.eq_top.symm ▸ Submodule.mem_top
    obtain ⟨d, hd, e, he, hsum⟩ := Submodule.mem_sup.mp hmem
    have ha_eq : a = Additive.toMul d * Additive.toMul e := by
      have := congrArg Additive.toMul hsum
      simpa using this.symm
    rw [ha_eq]
    exact Subgroup.mul_mem_sup hd he
  let _ := moduleZModOfPowPrime (fun e : E ↦ Subtype.ext (hexp e.1))
  let k := Module.finrank (ZMod p) (Additive E)
  let b := Module.finBasis (ZMod p) (Additive E)
  let ePi : E ≃* (Fin k → Multiplicative (ZMod p)) :=
    { toFun := fun e i ↦ Multiplicative.ofAdd (b.repr (Additive.ofMul e) i)
      invFun := fun f ↦
        Additive.toMul (b.repr.symm (Finsupp.equivFunOnFinite.symm
          (fun i ↦ Multiplicative.toAdd (f i))))
      left_inv := fun e ↦ by
        have hrepr : Finsupp.equivFunOnFinite.symm (fun i ↦ b.repr (Additive.ofMul e) i) =
            b.repr (Additive.ofMul e) :=
          Finsupp.equivFunOnFinite.symm_apply_apply (b.repr (Additive.ofMul e))
        simp only [toAdd_ofAdd, hrepr, LinearEquiv.symm_apply_apply, toMul_ofMul]
      right_inv := fun f ↦ by
        funext i
        simp only [ofMul_toMul, LinearEquiv.apply_symm_apply,
          Finsupp.equivFunOnFinite_symm_apply_apply, ofAdd_toAdd]
      map_mul' := fun e₁ e₂ ↦ by
        funext i
        simp only [Pi.mul_apply, ofMul_mul, map_add, Finsupp.coe_add, Pi.add_apply, ofAdd_add] }
  exact ⟨E, k, hdisj, hsup, ⟨ePi⟩⟩

private noncomputable def zmodPrimeSqMulEquivOfOrderOf {p : ℕ} [Fact p.Prime]
    {C : Type*} [Group C] [Finite C] (c₀ : C) (hord : orderOf c₀ = p ^ 2)
    (htop : Subgroup.zpowers c₀ = ⊤) :
    Multiplicative (ZMod (p ^ 2)) ≃* C := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < p ^ 2 := pow_pos hp.pos 2
  have : NeZero (p ^ 2) := ⟨hpos.ne'⟩
  let φ : Multiplicative (ZMod (p ^ 2)) →* C :=
    { toFun := fun x ↦ c₀ ^ (Multiplicative.toAdd x).val
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have hval : (Multiplicative.toAdd (x * y)).val =
            ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % (p ^ 2) := by
          rw [toAdd_mul]; exact ZMod.val_add _ _
        change c₀ ^ (Multiplicative.toAdd (x * y)).val =
          c₀ ^ (Multiplicative.toAdd x).val * c₀ ^ (Multiplicative.toAdd y).val
        have hc₀_p2 : c₀ ^ (p ^ 2) = 1 := hord ▸ pow_orderOf_eq_one c₀
        have hmod := Nat.div_add_mod
          ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) (p ^ 2)
        have hexp_add : c₀ ^ ((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) =
            c₀ ^ (((Multiplicative.toAdd x).val + (Multiplicative.toAdd y).val) % (p ^ 2)) := by
          conv_lhs => rw [← hmod, pow_add, pow_mul, hc₀_p2, one_pow, one_mul]
        rw [hval, ← hexp_add, pow_add] }
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_one]; intro x hx
    have hx' : c₀ ^ (Multiplicative.toAdd x).val = 1 := hx
    have hdvd : orderOf c₀ ∣ (Multiplicative.toAdd x).val := orderOf_dvd_of_pow_eq_one hx'
    rw [hord] at hdvd
    have hlt := ZMod.val_lt (Multiplicative.toAdd x)
    have hval0 : (Multiplicative.toAdd x).val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    exact Multiplicative.toAdd.injective (ZMod.val_injective (p ^ 2) (by simpa using hval0))
  have hcard : Nat.card (Multiplicative (ZMod (p ^ 2))) = Nat.card C := by
    rw [natCard_eq_of_equiv Multiplicative.toAdd, Nat.card_zmod,
      ← natCard_eq_of_equiv Subgroup.topEquiv.toEquiv, ← htop, Nat.card_zpowers, hord]
  let _ := Fintype.ofFinite (Multiplicative (ZMod (p ^ 2)))
  let _ := Fintype.ofFinite C
  exact MulEquiv.ofBijective φ ((Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hinj, Nat.card_eq_fintype_card.symm.trans (hcard.trans Nat.card_eq_fintype_card)⟩)

end ElemAbelianAndDirectProduct

/-! ### 2. Structural Splitting of Generalized Extraspecial $p$-Groups -/

section GeneralizedCenterSplit

private theorem exists_extraspecial_compl_center {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hG : IsGeneralizedExtraspecialPGroup p G) :
    ∃ W : Subgroup G,
      commutator G ≤ W ∧ W ⊓ Subgroup.center G = commutator G ∧
      W ⊔ Subgroup.center G = ⊤ ∧
      (∀ g : G, ∃ w ∈ W, ∃ z ∈ Subgroup.center G, g = w * z) ∧
      IsExtraspecialPGroup p W := by
  obtain ⟨_, hP, hΦ, hDcard, hD_le_Z⟩ := hG
  have hp : p.Prime := Fact.out
  have hcomm := hP.isMulCommutative_quotient_frattini
  let _ : CommGroup (G ⧸ frattini G) :=
    { mul_comm := fun a b ↦ hcomm.is_comm.comm a b }
  let _ := moduleZModOfPowPrime (fun q : G ⧸ frattini G ↦ hP.quotient_frattini_pow_eq_one q)
  let U : Submodule (ZMod p) (Additive (G ⧸ frattini G)) :=
    { carrier := {v | ∃ z ∈ Subgroup.center G, Additive.ofMul (z : G ⧸ frattini G) = v}
      add_mem' := by
        rintro _ _ ⟨z₁, hz₁, rfl⟩ ⟨z₂, hz₂, rfl⟩
        exact ⟨z₁ * z₂, Subgroup.mul_mem _ hz₁ hz₂, by rw [QuotientGroup.mk_mul, ofMul_mul]⟩
      zero_mem' := ⟨1, Subgroup.one_mem _, by rw [QuotientGroup.mk_one, ofMul_one]⟩
      smul_mem' := by
        rintro c _ ⟨z, hz, rfl⟩
        refine ⟨z ^ c.val, Subgroup.pow_mem _ hz c.val, ?_⟩
        change Additive.ofMul ((z ^ c.val : G) : G ⧸ frattini G) =
          Additive.ofMul ((z : G ⧸ frattini G) ^ c.val)
        rw [QuotientGroup.mk_pow] }
  obtain ⟨W₀, hUW⟩ := Submodule.exists_isCompl U
  let W : Subgroup G :=
    { carrier := {g | Additive.ofMul (g : G ⧸ frattini G) ∈ W₀}
      mul_mem' := fun ha hb ↦ by
        change Additive.ofMul (((_ * _) : G) : G ⧸ frattini G) ∈ W₀
        rw [QuotientGroup.mk_mul, ofMul_mul]; exact W₀.add_mem ha hb
      one_mem' := by
        change Additive.ofMul ((1 : G) : G ⧸ frattini G) ∈ W₀
        rw [QuotientGroup.mk_one, ofMul_one]; exact W₀.zero_mem
      inv_mem' := fun ha ↦ by
        change Additive.ofMul ((_⁻¹ : G) : G ⧸ frattini G) ∈ W₀
        rw [QuotientGroup.mk_inv, ofMul_inv]; exact W₀.neg_mem ha }
  have hΦ_le_W : frattini G ≤ W := fun g hg ↦ by
    change Additive.ofMul (g : G ⧸ frattini G) ∈ W₀
    rw [(QuotientGroup.eq_one_iff g).mpr hg, ofMul_one]; exact W₀.zero_mem
  have hD_le_W : commutator G ≤ W := hΦ.symm ▸ hΦ_le_W
  have hWZ_inf : W ⊓ Subgroup.center G = commutator G := by
    refine le_antisymm ?_ (le_inf hD_le_W hD_le_Z)
    intro x hx
    have h0 : Additive.ofMul (x : G ⧸ frattini G) = 0 :=
      Submodule.disjoint_def.mp hUW.disjoint (Additive.ofMul (x : G ⧸ frattini G))
        ⟨x, hx.2, rfl⟩ hx.1
    exact hΦ.symm ▸ (QuotientGroup.eq_one_iff x).mp (Additive.ofMul.injective h0)
  have hWZ_mul : ∀ g : G, ∃ w ∈ W, ∃ z ∈ Subgroup.center G, g = w * z := by
    intro g
    have hmem : Additive.ofMul (g : G ⧸ frattini G) ∈ U ⊔ W₀ :=
      hUW.codisjoint.eq_top.symm ▸ Submodule.mem_top
    obtain ⟨u, hu, w, hw, hsum⟩ := Submodule.mem_sup.mp hmem
    obtain ⟨z, hz, rfl⟩ := hu
    have hzg : z⁻¹ * g ∈ W := by
      change Additive.ofMul (((z⁻¹ * g : G) : G ⧸ frattini G)) ∈ W₀
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, ofMul_mul, ofMul_inv, ← hsum,
        neg_add_cancel_left]
      exact hw
    refine ⟨z⁻¹ * g, hzg, z, hz, ?_⟩
    rw [Subgroup.mem_center_iff.mp hz (z⁻¹ * g), mul_inv_cancel_left]
  have hWZ_sup : W ⊔ Subgroup.center G = ⊤ := by
    rw [eq_top_iff]; intro g _
    obtain ⟨w, hw, z, hz, rfl⟩ := hWZ_mul g
    exact Subgroup.mul_mem_sup hw hz
  have hZW_eq : Subgroup.center W = (commutator G).subgroupOf W := by
    ext w; constructor
    · intro hw
      have hwZ : (w : G) ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g ↦ by
        obtain ⟨w', hw', z', hz', rfl⟩ := hWZ_mul g
        have h1 : w' * (w : G) = (w : G) * w' :=
          congrArg Subtype.val (Subgroup.mem_center_iff.mp hw ⟨w', hw'⟩)
        have h2 : z' * (w : G) = (w : G) * z' := (Subgroup.mem_center_iff.mp hz' w.1).symm
        rw [mul_assoc, h2, ← mul_assoc, h1, mul_assoc]
      have hwD : (w : G) ∈ commutator G := hWZ_inf ▸ Subgroup.mem_inf.mpr ⟨w.2, hwZ⟩
      exact hwD
    · intro hw; exact Subgroup.mem_center_iff.mpr fun y ↦
        Subtype.ext (Subgroup.mem_center_iff.mp (hD_le_Z hw) y.1)
  have hZW_card : Nat.card ↥(Subgroup.center W) = p := by
    rw [hZW_eq]
    have heq := natCard_eq_of_equiv
      (Subgroup.equivMapOfInjective ((commutator G).subgroupOf W) W.subtype
        W.subtype_injective).toEquiv
    rwa [Subgroup.map_subgroupOf_eq_of_le hD_le_W, hDcard] at heq
  have hW_noncomm : ¬ IsMulCommutative W := fun hcomm ↦ by
    have hG_comm : IsMulCommutative G := ⟨⟨fun a b ↦ by
      obtain ⟨w₁, hw₁, z₁, hz₁, rfl⟩ := hWZ_mul a
      obtain ⟨w₂, hw₂, z₂, hz₂, rfl⟩ := hWZ_mul b
      have hw12 : w₁ * w₂ = w₂ * w₁ :=
        congrArg Subtype.val (@mul_comm' W _ hcomm ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩)
      have hz1_w2 : z₁ * w₂ = w₂ * z₁ := (Subgroup.mem_center_iff.mp hz₁ w₂).symm
      have hw1_z2 : w₁ * z₂ = z₂ * w₁ := Subgroup.mem_center_iff.mp hz₂ w₁
      have hz12 : z₁ * z₂ = z₂ * z₁ := (Subgroup.mem_center_iff.mp hz₁ z₂).symm
      calc (w₁ * z₁) * (w₂ * z₂) = w₁ * (z₁ * w₂) * z₂ := by group
        _ = w₁ * (w₂ * z₁) * z₂ := by rw [hz1_w2]
        _ = (w₁ * w₂) * (z₁ * z₂) := by group
        _ = (w₂ * w₁) * (z₂ * z₁) := by rw [hw12, hz12]
        _ = w₂ * (w₁ * z₂) * z₁ := by group
        _ = w₂ * (z₂ * w₁) * z₁ := by rw [hw1_z2]
        _ = (w₂ * z₂) * (w₁ * z₁) := by group⟩⟩
    have hD_bot : commutator G = ⊥ := by
      rw [_root_.commutator_def, eq_bot_iff, Subgroup.commutator_le]
      intro x _ y _
      exact Subgroup.mem_bot.mpr
        (commutatorElement_eq_one_iff_mul_comm.mpr (@mul_comm' G _ hG_comm x y))
    have hbot_card : Nat.card ↥(⊥ : Subgroup G) = 1 := Nat.card_unique
    rw [hD_bot, hbot_card] at hDcard
    exact hp.ne_one hDcard.symm
  have hW_comm_le : commutator W ≤ Subgroup.center W := by
    rw [_root_.commutator_def, Subgroup.commutator_le]; intro a _ b _; rw [hZW_eq]
    exact _root_.commutator_def G ▸
      Subgroup.commutator_mem_commutator (Subgroup.mem_top a.1) (Subgroup.mem_top b.1)
  have hW_comm_ne_bot : commutator W ≠ ⊥ := fun hbot ↦
    hW_noncomm ⟨⟨fun a b ↦ commutatorElement_eq_one_iff_mul_comm.mp <| Subgroup.mem_bot.mp <|
      hbot ▸ _root_.commutator_def W ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)⟩⟩
  have hW_comm_eq : commutator W = Subgroup.center W := by
    have hdvd := Subgroup.card_dvd_of_le hW_comm_le; rw [hZW_card] at hdvd
    have hcard_c : Nat.card ↥(commutator W) = p := (hp.eq_one_or_self_of_dvd _ hdvd).resolve_left
      fun h1 ↦ hW_comm_ne_bot (Subgroup.eq_bot_of_card_eq _ h1)
    exact Subgroup.eq_of_le_of_card_ge hW_comm_le (by rw [hZW_card, hcard_c])
  have hW_P : IsPGroup p W := hP.to_subgroup W
  have hW_frat : frattini W = commutator W := by
    rw [hW_P.frattini_eq_top_agemo_sup_commutator, sup_eq_right]
    refine Subgroup.agemo_le_iff.mpr fun x _ ↦ ?_
    rw [pow_one, hW_comm_eq, hZW_eq]
    have hxΦ : x.1 ^ p ∈ frattini G :=
      (QuotientGroup.eq_one_iff (x.1 ^ p)).mp (by
        rw [QuotientGroup.mk_pow]; exact hP.mk_quotient_frattini_pow_eq_one x.1)
    exact hΦ.symm.le hxΦ
  exact ⟨W, hD_le_W, hWZ_inf, hWZ_sup, hWZ_mul,
    isExtraspecialPGroup_iff.mpr ⟨hW_P, hW_frat, hW_comm_eq, hZW_card⟩⟩

private theorem exists_center_split_of_isGeneralizedExtraspecialPGroup {p : ℕ} [Fact p.Prime]
    {G : Type*} [Group G] (hG : IsGeneralizedExtraspecialPGroup p G) :
    ∃ (W : Subgroup G), IsExtraspecialPGroup p W ∧
      ((∃ k : ℕ, Nonempty (G ≃* W × (Fin k → Multiplicative (ZMod p)))) ∨
       (∃ (k : ℕ)
          (θ : ↥(Subgroup.center W) ≃*
            ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))))),
          Nonempty (G ≃*
            Group.CentralProduct (le_refl (Subgroup.center W))
              (by rw [Subgroup.center_eq_top]; exact le_top) θ ×
              (Fin k → Multiplicative (ZMod p))) ∧
          (Nonempty (↥(Subgroup.center G) ≃* Multiplicative (ZMod (p ^ 2))) → k = 0))) := by
  obtain ⟨W, hD_le_W, hWZ_inf, hWZ_sup, hWZ_mul, hW_esp⟩ := exists_extraspecial_compl_center hG
  obtain ⟨_, hP, hΦ, hDcard, hD_le_Z⟩ := hG
  have hp : p.Prime := Fact.out
  let Z := Subgroup.center G
  let _ : CommGroup Z :=
    { mul_comm := fun a b ↦ Subtype.ext (Subgroup.mem_center_iff.mp a.2 b.1).symm }
  let D_Z : Subgroup Z := (commutator G).subgroupOf Z
  let _ := Fintype.ofFinite D_Z
  have hDZ_card : Nat.card D_Z = p := by
    have heq := natCard_eq_of_equiv
      (Subgroup.equivMapOfInjective D_Z Z.subtype Z.subtype_injective).toEquiv
    rwa [Subgroup.map_subgroupOf_eq_of_le hD_le_Z, hDcard] at heq
  let powHom : Z →* D_Z :=
    { toFun := fun z ↦ ⟨z ^ p, hΦ.symm.le ((QuotientGroup.eq_one_iff (z.1 ^ p)).mp (by
        rw [QuotientGroup.mk_pow]; exact hP.mk_quotient_frattini_pow_eq_one z.1))⟩
      map_one' := Subtype.ext (one_pow p)
      map_mul' := fun a b ↦ Subtype.ext (mul_pow a b p) }
  have hdvd_range : Nat.card powHom.range ∣ p :=
    hDZ_card ▸ Subgroup.card_subgroup_dvd_card powHom.range
  rcases (Nat.dvd_prime hp).mp hdvd_range with hrange1 | hrange_p
  · have hrange_bot : powHom.range = ⊥ := Subgroup.eq_bot_of_card_eq _ hrange1
    have hexp_Z : ∀ z : Z, z ^ p = 1 := fun z ↦ by
      have hz_mem : powHom z ∈ (⊥ : Subgroup D_Z) := hrange_bot ▸ ⟨z, rfl⟩
      exact congrArg Subtype.val (Subgroup.mem_bot.mp hz_mem)
    obtain ⟨E, k, hDE_disj, hDE_sup, ⟨ePi⟩⟩ := exists_compl_elemAbelianMulEquivPi hexp_Z D_Z
    let E_G : Subgroup G := E.map Z.subtype
    have hWE_comm : ∀ w ∈ W, ∀ e ∈ E_G, Commute w e := by
      rintro w _ _ ⟨z, _, rfl⟩
      change w * z.1 = z.1 * w
      exact Subgroup.mem_center_iff.mp z.2 w
    have hWE_disj : W ⊓ E_G = ⊥ := by
      rw [eq_bot_iff]; rintro x ⟨hxW, z, hzE, rfl⟩
      have hzD : z ∈ D_Z := by
        change z.1 ∈ commutator G
        exact hWZ_inf ▸ Subgroup.mem_inf.mpr ⟨hxW, z.2⟩
      have hz1 : z = 1 := Subgroup.mem_bot.mp (hDE_disj ▸ Subgroup.mem_inf.mpr ⟨hzD, hzE⟩)
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val hz1)
    have hWE_sup : W ⊔ E_G = ⊤ := by
      rw [eq_top_iff]; intro g _
      obtain ⟨w, hwW, z, hzZ, rfl⟩ := hWZ_mul g
      have hz_mem : (⟨z, hzZ⟩ : Z) ∈ D_Z ⊔ E := hDE_sup.symm ▸ Subgroup.mem_top _
      have hz_map : z ∈ (D_Z ⊔ E).map Z.subtype := ⟨⟨z, hzZ⟩, hz_mem, rfl⟩
      rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le hD_le_Z] at hz_map
      have hle_WE : commutator G ⊔ E_G ≤ W ⊔ E_G :=
        sup_le (fun d hd ↦ Subgroup.mem_sup_left (hD_le_W hd)) le_sup_right
      exact Subgroup.mul_mem (W ⊔ E_G) (Subgroup.mem_sup_left hwW) (hle_WE hz_map)
    let eWE := mulEquivProdOfCommuteOfDisjointSup W E_G hWE_comm hWE_disj hWE_sup
    let eEG : E ≃* E_G := Subgroup.equivMapOfInjective E Z.subtype Z.subtype_injective
    refine ⟨W, hW_esp, Or.inl ⟨k, ⟨eWE.symm.trans
      ((MulEquiv.refl W).prodCongr (eEG.symm.trans ePi))⟩⟩⟩
  · have hrange_top : powHom.range = ⊤ :=
      subgroup_eq_of_le_of_natCard_eq le_top
        (hrange_p.trans ((natCard_eq_of_equiv Subgroup.topEquiv.toEquiv).trans hDZ_card).symm)
    have : Nontrivial D_Z :=
      Finite.one_lt_card_iff_nontrivial.mp (hDZ_card.symm ▸ hp.one_lt)
    obtain ⟨d₀, hd₀⟩ := exists_ne (1 : D_Z)
    obtain ⟨c₀, hc₀⟩ := MonoidHom.range_eq_top.mp hrange_top d₀
    have hc₀p_ne : c₀ ^ p ≠ 1 :=
      fun h1 ↦ hd₀ (hc₀.symm.trans (Subtype.ext h1))
    have hc₀p2 : c₀ ^ (p ^ 2) = 1 := by
      rw [sq, pow_mul]
      have hd₀p : d₀ ^ p = 1 := by
        rw [← hDZ_card, Nat.card_eq_fintype_card]; exact pow_card_eq_one
      have hcp_eq : c₀ ^ p = (d₀ : Z) := congrArg (fun u : D_Z ↦ (u : Z)) hc₀
      rw [hcp_eq]
      exact congrArg (fun u : D_Z ↦ (u : Z)) hd₀p
    have hord_c₀ : orderOf c₀ = p ^ 2 := by
      have hdvd : orderOf c₀ ∣ p ^ 2 := orderOf_dvd_of_pow_eq_one hc₀p2
      rw [Nat.dvd_prime_pow hp] at hdvd
      obtain ⟨r, hr_le, hr_eq⟩ := hdvd
      interval_cases r
      · exfalso; apply hc₀p_ne
        have hc1 : c₀ = 1 := orderOf_eq_one_iff.mp (by simpa using hr_eq)
        rw [hc1, one_pow]
      · exfalso; apply hc₀p_ne
        rw [← pow_orderOf_eq_one c₀, hr_eq, pow_one]
      · simpa using hr_eq
    let C : Subgroup Z := Subgroup.zpowers c₀
    have hC_card : Nat.card C = p ^ 2 := (Nat.card_zpowers c₀).trans hord_c₀
    have htop_D : Subgroup.zpowers d₀ = ⊤ :=
      subgroup_eq_of_le_of_natCard_eq le_top
        (by
          have hd₀p : d₀ ^ p = 1 := by
            rw [← hDZ_card, Nat.card_eq_fintype_card]; exact pow_card_eq_one
          rw [Nat.card_zpowers, orderOf_eq_prime hd₀p hd₀,
            natCard_eq_of_equiv Subgroup.topEquiv.toEquiv, hDZ_card])
    have hd₀_val : (d₀ : Z) = c₀ ^ p := (congrArg Subtype.val hc₀).symm
    have hDZ_le_C : D_Z ≤ C := by
      intro d hd
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp
        (htop_D.symm ▸ Subgroup.mem_top (⟨d, hd⟩ : D_Z))
      have hd_eq : d = c₀ ^ ((p : ℤ) * j) := by
        rw [zpow_mul, zpow_natCast, ← hd₀_val]
        exact (congrArg Subtype.val hj).symm
      rw [hd_eq]
      exact Subgroup.zpow_mem_zpowers c₀ _
    let K₀ : Subgroup Z := powHom.ker
    let _ : CommGroup K₀ :=
      { mul_comm := fun a b ↦
          Subtype.ext (Subtype.ext (Subgroup.mem_center_iff.mp a.1.2 b.1.1).symm) }
    have hDZ_le_K₀ : D_Z ≤ K₀ := fun d hd ↦ by
      rw [MonoidHom.mem_ker]
      have hdp : (⟨d, hd⟩ : D_Z) ^ p = 1 := by
        rw [← hDZ_card, Nat.card_eq_fintype_card]; exact pow_card_eq_one
      exact Subtype.ext (congrArg (Subtype.val : D_Z → Z) hdp)
    have hexp_K₀ : ∀ z : K₀, z ^ p = 1 := fun z ↦
      Subtype.ext (congrArg (Subtype.val : D_Z → Z) (MonoidHom.mem_ker.mp z.2))
    obtain ⟨E₀, k, hDE₀_disj, hDE₀_sup, ⟨ePi⟩⟩ :=
      exists_compl_elemAbelianMulEquivPi hexp_K₀ (D_Z.subgroupOf K₀)
    let E : Subgroup Z := E₀.map K₀.subtype
    have hCK₀_eq : C ⊓ K₀ = D_Z := by
      refine le_antisymm ?_ (le_inf hDZ_le_C hDZ_le_K₀)
      rintro z ⟨⟨i, rfl⟩, hzK⟩
      dsimp only at hzK ⊢
      have hip : p ^ 2 ∣ (i * (p : ℤ)).natAbs := by
        have h1 : c₀ ^ (i * (p : ℤ)) = 1 := by
          rw [zpow_mul, zpow_natCast]
          exact congrArg (Subtype.val : D_Z → Z) (MonoidHom.mem_ker.mp hzK)
        rw [← hord_c₀]
        exact Int.natCast_dvd.mp (orderOf_dvd_iff_zpow_eq_one.mpr h1)
      have hp_dvd_i : (p : ℤ) ∣ i := by
        have h2 : p * p ∣ i.natAbs * p := by
          simpa [sq, Int.natAbs_mul] using hip
        exact Int.ofNat_dvd_left.mpr (Nat.dvd_of_mul_dvd_mul_right hp.pos h2)
      obtain ⟨q, rfl⟩ := hp_dvd_i
      have hcp_mem : c₀ ^ p ∈ D_Z := hd₀_val ▸ d₀.2
      have hzpow_mem : (c₀ ^ p) ^ q ∈ D_Z := Subgroup.zpow_mem D_Z hcp_mem q
      have heq_pow : c₀ ^ ((p : ℤ) * q) = (c₀ ^ p) ^ q := by
        rw [zpow_mul, zpow_natCast]
      exact heq_pow.symm ▸ hzpow_mem
    have hCE_disj : C ⊓ E = ⊥ := by
      rw [eq_bot_iff]; rintro z ⟨hzC, w, hwE, rfl⟩
      have hwD : w ∈ D_Z.subgroupOf K₀ := hCK₀_eq ▸ Subgroup.mem_inf.mpr ⟨hzC, w.2⟩
      have hw1 : w = 1 := Subgroup.mem_bot.mp (hDE₀_disj ▸ Subgroup.mem_inf.mpr ⟨hwD, hwE⟩)
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val hw1)
    have hCE_sup : C ⊔ E = ⊤ := by
      rw [eq_top_iff]; intro z _
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp
        (by rw [hc₀, htop_D]; exact Subgroup.mem_top (powHom z) :
          powHom z ∈ Subgroup.zpowers (powHom c₀))
      have hzk : z * (c₀ ^ j)⁻¹ ∈ K₀ := by
        rw [MonoidHom.mem_ker, map_mul, map_inv, map_zpow, hj, mul_inv_cancel]
      have hmem_E₀ : (⟨z * (c₀ ^ j)⁻¹, hzk⟩ : K₀) ∈ D_Z.subgroupOf K₀ ⊔ E₀ :=
        hDE₀_sup.symm ▸ Subgroup.mem_top _
      have hmem_map : z * (c₀ ^ j)⁻¹ ∈ (D_Z.subgroupOf K₀ ⊔ E₀).map K₀.subtype :=
        ⟨⟨z * (c₀ ^ j)⁻¹, hzk⟩, hmem_E₀, rfl⟩
      rw [Subgroup.map_sup, Subgroup.map_subgroupOf_eq_of_le hDZ_le_K₀] at hmem_map
      have hle_CE : D_Z ⊔ E ≤ C ⊔ E :=
        sup_le (fun d hd ↦ Subgroup.mem_sup_left (hDZ_le_C hd)) le_sup_right
      rw [← inv_mul_cancel_right z (c₀ ^ j)]
      exact Subgroup.mul_mem (C ⊔ E) (hle_CE hmem_map)
        (Subgroup.mem_sup_left (Subgroup.zpow_mem_zpowers c₀ j))
    let C_G : Subgroup G := C.map Z.subtype
    let E_G : Subgroup G := E.map Z.subtype
    have hWC_comm : ∀ w ∈ W, ∀ c ∈ C_G, Commute w c := by
      rintro w _ _ ⟨z, _, rfl⟩
      change w * z.1 = z.1 * w
      exact Subgroup.mem_center_iff.mp z.2 w
    have hWC_inf : W ⊓ C_G = commutator G := by
      refine le_antisymm ?_ (le_inf hD_le_W ?_)
      · rintro x ⟨hxW, z, _, rfl⟩
        exact hWZ_inf ▸ Subgroup.mem_inf.mpr ⟨hxW, z.2⟩
      · intro d hd
        have hdZ : (⟨d, hD_le_Z hd⟩ : Z) ∈ D_Z := hd
        exact ⟨⟨d, hD_le_Z hd⟩, hDZ_le_C hdZ, rfl⟩
    let H₀ : Subgroup G := W ⊔ C_G
    have hH₀E_comm : ∀ h ∈ H₀, ∀ e ∈ E_G, Commute h e := by
      rintro h _ _ ⟨z, _, rfl⟩
      change h * z.1 = z.1 * h
      exact Subgroup.mem_center_iff.mp z.2 h
    have hH₀_eq_mul : ∀ x ∈ H₀, ∃ w ∈ W, ∃ c ∈ C_G, x = w * c := by
      let M : Subgroup G :=
        { carrier := {x | ∃ w ∈ W, ∃ c ∈ C_G, x = w * c}
          mul_mem' := by
            rintro _ _ ⟨w₁, hw₁, c₁, hc₁, rfl⟩ ⟨w₂, hw₂, c₂, hc₂, rfl⟩
            refine ⟨w₁ * w₂, W.mul_mem hw₁ hw₂, c₁ * c₂, C_G.mul_mem hc₁ hc₂, ?_⟩
            rw [mul_assoc, ← mul_assoc c₁, (hWC_comm w₂ hw₂ c₁ hc₁).symm.eq, mul_assoc, mul_assoc]
          one_mem' := ⟨1, W.one_mem, 1, C_G.one_mem, (mul_one 1).symm⟩
          inv_mem' := by
            rintro _ ⟨w, hw, c, hc, rfl⟩
            refine ⟨w⁻¹, W.inv_mem hw, c⁻¹, C_G.inv_mem hc, ?_⟩
            rw [mul_inv_rev, (hWC_comm w⁻¹ (W.inv_mem hw) c⁻¹ (C_G.inv_mem hc)).eq] }
      have hle_M : H₀ ≤ M := sup_le
        (fun w hw ↦ ⟨w, hw, 1, C_G.one_mem, (mul_one w).symm⟩)
        (fun c hc ↦ ⟨1, W.one_mem, c, hc, (one_mul c).symm⟩)
      exact fun x hx ↦ hle_M hx
    have hH₀E_disj : H₀ ⊓ E_G = ⊥ := by
      rw [eq_bot_iff]; rintro x ⟨hxH₀, zE, hzE, rfl⟩
      obtain ⟨w, hwW, c, ⟨zC, hzC, rfl⟩, hwc⟩ := hH₀_eq_mul _ hxH₀
      have hwZ : w ∈ Subgroup.center G := by
        have hw_eq : w = (zE : G) * (zC : G)⁻¹ := eq_mul_inv_of_mul_eq hwc.symm
        rw [hw_eq]; exact (Subgroup.center G).mul_mem zE.2 ((Subgroup.center G).inv_mem zC.2)
      have hwD : w ∈ commutator G := hWZ_inf ▸ Subgroup.mem_inf.mpr ⟨hwW, hwZ⟩
      obtain ⟨zW, hzW, hw_eq⟩ := (hWC_inf.symm.le hwD).2
      have hz_eq : zE = zW * zC := Subtype.ext (hwc.trans (by rw [← hw_eq]; rfl))
      have hz1 : zE = 1 := Subgroup.mem_bot.mp (hCE_disj ▸ Subgroup.mem_inf.mpr
        ⟨hz_eq ▸ C.mul_mem hzW hzC, hzE⟩)
      exact Subgroup.mem_bot.mpr (congrArg Subtype.val hz1)
    have hH₀E_sup : H₀ ⊔ E_G = ⊤ := by
      rw [eq_top_iff]; intro g _
      obtain ⟨w, hwW, z, hzZ, rfl⟩ := hWZ_mul g
      have hz_mem : (⟨z, hzZ⟩ : Z) ∈ C ⊔ E := hCE_sup.symm ▸ Subgroup.mem_top _
      have hz_map : z ∈ (C ⊔ E).map Z.subtype := ⟨⟨z, hzZ⟩, hz_mem, rfl⟩
      rw [Subgroup.map_sup] at hz_map
      have hz_sup : z ∈ H₀ ⊔ E_G :=
        (sup_le (fun y hyC ↦ Subgroup.mem_sup_left (Subgroup.mem_sup_right hyC)) le_sup_right :
          C_G ⊔ E_G ≤ H₀ ⊔ E_G) hz_map
      exact Subgroup.mul_mem (H₀ ⊔ E_G) (Subgroup.mem_sup_left (Subgroup.mem_sup_left hwW)) hz_sup
    let eH₀E := mulEquivProdOfCommuteOfDisjointSup H₀ E_G hH₀E_comm hH₀E_disj hH₀E_sup
    let eEG : E₀ ≃* E_G :=
      (Subgroup.equivMapOfInjective E₀ K₀.subtype K₀.subtype_injective).trans
        (Subgroup.equivMapOfInjective E Z.subtype Z.subtype_injective)
    let c₀' : C := ⟨c₀, Subgroup.mem_zpowers c₀⟩
    have hord_c₀' : orderOf c₀' = p ^ 2 := (Subgroup.orderOf_mk c₀ _).trans hord_c₀
    have htop_c₀' : Subgroup.zpowers c₀' = ⊤ := eq_top_iff.mpr fun ⟨x, hx⟩ _ ↦
      let ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hx
      Subgroup.mem_zpowers_iff.mpr ⟨m, Subtype.ext hm⟩
    let eC_base : Multiplicative (ZMod (p ^ 2)) ≃* C_G :=
      (zmodPrimeSqMulEquivOfOrderOf c₀' hord_c₀' htop_c₀').trans
        (Subgroup.equivMapOfInjective C Z.subtype Z.subtype_injective)
    let Z_p2 : Subgroup (Multiplicative (ZMod (p ^ 2))) :=
      Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))
    have hZ_p2 : Z_p2 ≤ Subgroup.center (Multiplicative (ZMod (p ^ 2))) := by
      rw [Subgroup.center_eq_top]; exact le_top
    have heC_gen : (eC_base (Multiplicative.ofAdd (p : ZMod (p ^ 2))) : G) = (d₀ : G) := by
      have hp_lt : p < p ^ 2 := by nlinarith [hp.one_lt]
      have hval : (p : ZMod (p ^ 2)).val = p := ZMod.val_natCast_of_lt hp_lt
      change ((c₀ ^ (p : ZMod (p ^ 2)).val : Z) : G) = (d₀ : G)
      rw [hval, ← hd₀_val]
    have hZ_p2_image : Z_p2.map eC_base.toMonoidHom = (commutator G).subgroupOf C_G := by
      refine subgroup_eq_of_le_of_natCard_eq ?_ ?_
      · rw [Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le]
        change (eC_base (Multiplicative.ofAdd (p : ZMod (p ^ 2))) : G) ∈ commutator G
        rw [heC_gen]; exact d₀.2
      · have hcard_lhs : Nat.card ↥(Z_p2.map eC_base.toMonoidHom) = p :=
          (natCard_eq_of_equiv
            (Z_p2.equivMapOfInjective eC_base.toMonoidHom eC_base.injective).toEquiv).symm.trans
            (natCard_zpowers_primeSq p)
        have hcard_rhs : Nat.card ↥((commutator G).subgroupOf C_G) = p := by
          have heq := natCard_eq_of_equiv
            (Subgroup.equivMapOfInjective ((commutator G).subgroupOf C_G) C_G.subtype
              C_G.subtype_injective).toEquiv
          have hD_le_CG : commutator G ≤ C_G := fun d hd ↦
            ⟨⟨d, hD_le_Z hd⟩, hDZ_le_C hd, rfl⟩
          rwa [Subgroup.map_subgroupOf_eq_of_le hD_le_CG, hDcard] at heq
        exact hcard_lhs.trans hcard_rhs.symm
    have hZW_eq : Subgroup.center W = (commutator G).subgroupOf W := by
      refine subgroup_eq_of_le_of_natCard_eq ?_ ?_
      · rw [← (isExtraspecialPGroup_iff.mp hW_esp).2.2.1, _root_.commutator_def,
          Subgroup.commutator_le]
        intro a _ b _
        exact _root_.commutator_def G ▸
          Subgroup.commutator_mem_commutator (Subgroup.mem_top a.1) (Subgroup.mem_top b.1)
      · have hcard_rhs : Nat.card ↥((commutator G).subgroupOf W) = p := by
          have heq := natCard_eq_of_equiv
            (Subgroup.equivMapOfInjective ((commutator G).subgroupOf W) W.subtype
              W.subtype_injective).toEquiv
          rwa [Subgroup.map_subgroupOf_eq_of_le hD_le_W, hDcard] at heq
        exact (isExtraspecialPGroup_iff.mp hW_esp).2.2.2.trans hcard_rhs.symm
    let eW_to_D : ↥(Subgroup.center W) ≃* commutator G :=
      (MulEquiv.subgroupCongr hZW_eq).trans
        ((Subgroup.equivMapOfInjective ((commutator G).subgroupOf W) W.subtype
          W.subtype_injective).trans (MulEquiv.subgroupCongr
            (Subgroup.map_subgroupOf_eq_of_le hD_le_W)))
    let eC_to_D : ↥((commutator G).subgroupOf C_G) ≃* commutator G :=
      (Subgroup.equivMapOfInjective ((commutator G).subgroupOf C_G) C_G.subtype
        C_G.subtype_injective).trans (MulEquiv.subgroupCongr
          (Subgroup.map_subgroupOf_eq_of_le (fun d hd ↦
            ⟨⟨d, hD_le_Z hd⟩, hDZ_le_C hd, rfl⟩)))
    let e_right : ↥Z_p2 ≃* ↥((commutator G).subgroupOf C_G) :=
      (Z_p2.equivMapOfInjective eC_base.toMonoidHom eC_base.injective).trans
        (MulEquiv.subgroupCongr hZ_p2_image)
    let θ : ↥(Subgroup.center W) ≃* ↥Z_p2 :=
      (eW_to_D.trans eC_to_D.symm).trans e_right.symm
    let iW : W →* H₀ := Subgroup.inclusion le_sup_left
    let iC : Multiplicative (ZMod (p ^ 2)) →* H₀ :=
      (Subgroup.inclusion le_sup_right).comp eC_base.toMonoidHom
    let ψ := centralProductLiftHom (le_refl (Subgroup.center W)) hZ_p2 θ iW iC
      (fun w c ↦ by
        dsimp only [iW, iC]
        exact Subtype.ext (hWC_comm w.1 w.2 (eC_base c).1 (eC_base c).2).eq)
      (fun z ↦ Subtype.ext <| by
        change (z : G) = (eC_base (θ z : Multiplicative (ZMod (p ^ 2))) : G)
        have hstep1 : e_right (θ z) = eC_to_D.symm (eW_to_D z) :=
          e_right.apply_symm_apply _
        have hstep2 : eC_to_D (e_right (θ z)) = eW_to_D z := by
          rw [hstep1]; exact eC_to_D.apply_symm_apply _
        exact (congrArg (fun u : commutator G ↦ (u : G)) hstep2).symm)
    have hψ_surj : Function.Surjective ψ := MonoidHom.range_eq_top.mp <|
      le_antisymm le_top <| by
        rintro ⟨x, hx⟩ _
        obtain ⟨w, hw, c, hc, rfl⟩ := hH₀_eq_mul x hx
        refine ⟨Group.CentralProduct.inl _ hZ_p2 θ ⟨w, hw⟩ *
          Group.CentralProduct.inr _ hZ_p2 θ (eC_base.symm ⟨c, hc⟩), ?_⟩
        dsimp only [ψ]
        rw [map_mul, centralProductLiftHom_inl, centralProductLiftHom_inr]
        exact Subtype.ext (by simp [iW, iC])
    have hEG_card : Nat.card E_G = p ^ k := by
      have hcard_pi : Nat.card (Fin k → Multiplicative (ZMod p)) = p ^ k := by
        rw [Nat.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          natCard_eq_of_equiv Multiplicative.toAdd, Nat.card_zmod]
      exact (natCard_eq_of_equiv (eEG.symm.trans ePi).toEquiv).trans hcard_pi
    have hZ_card : Nat.card Z = p ^ (k + 2) := by
      let eCE := mulEquivProdOfCommuteOfDisjointSup C E
        (fun a _ b _ ↦ mul_comm a b) hCE_disj hCE_sup
      have hC_card' : Nat.card C = p ^ 2 := hC_card
      have hE_card' : Nat.card E = p ^ k :=
        (natCard_eq_of_equiv (Subgroup.equivMapOfInjective E Z.subtype
          Z.subtype_injective).toEquiv).trans hEG_card
      rw [← natCard_eq_of_equiv eCE.toEquiv, Nat.card_prod, hC_card', hE_card', pow_add, mul_comm]
    have hW_norm : W.Normal := ⟨fun w hw g ↦ by
      have hcomm_mem : g * w * g⁻¹ * w⁻¹ ∈ W := hD_le_W (_root_.commutator_def G ▸
        Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top w))
      simpa [mul_assoc] using W.mul_mem hcomm_mem hw⟩
    have hG_card_eq : Nat.card G = Nat.card W * p ^ (k + 1) := by
      have h1 : W.index * Nat.card W = Nat.card G := W.index_mul_card
      have h2 : W.relIndex Z * Nat.card ↥(W ⊓ Z) = Nat.card Z := W.relIndex_mul_card Z
      have hidx : W.relIndex Z = W.index := by
        rw [Subgroup.relIndex, Subgroup.index_eq_card, Subgroup.index_eq_card]
        have hZW_top : Z ⊔ W = ⊤ := by rw [sup_comm, hWZ_sup]
        have e1 := QuotientGroup.quotientInfEquivProdNormalQuotient Z W
        let φq := QuotientGroup.map (W.subgroupOf (Z ⊔ W)) W (Z ⊔ W).subtype (fun _ hx ↦ hx)
        have hφq_surj : Function.Surjective φq := fun q ↦
          QuotientGroup.induction_on q fun g ↦
            ⟨QuotientGroup.mk ⟨g, hZW_top.symm ▸ Subgroup.mem_top g⟩, rfl⟩
        have hφq_inj : Function.Injective φq :=
          (injective_iff_map_eq_one φq).mpr fun q hq ↦
            QuotientGroup.induction_on q
              (fun x hx ↦ (QuotientGroup.eq_one_iff x).mpr
                ((QuotientGroup.eq_one_iff (x : G)).mp hx)) hq
        have e2 : ((Z ⊔ W : Subgroup G) ⧸ W.subgroupOf (Z ⊔ W)) ≃* (G ⧸ W) :=
          MulEquiv.ofBijective φq ⟨hφq_inj, hφq_surj⟩
        exact (natCard_eq_of_equiv e1.toEquiv).trans (natCard_eq_of_equiv e2.toEquiv)
      rw [hidx, hWZ_inf, hDcard, hZ_card, show k + 2 = (k + 1) + 1 by omega, pow_succ] at h2
      have hidx_eq : W.index = p ^ (k + 1) := Nat.mul_right_cancel hp.pos h2
      rw [← h1, hidx_eq, mul_comm]
    have hH₀_card : Nat.card H₀ = Nat.card W * p := by
      have hG_prod : Nat.card G = Nat.card H₀ * p ^ k := by
        rw [← natCard_eq_of_equiv eH₀E.toEquiv, Nat.card_prod, hEG_card]
      rw [hG_prod, show k + 1 = 1 + k by omega, pow_add, pow_one, ← mul_assoc] at hG_card_eq
      exact Nat.mul_right_cancel (pow_pos hp.pos k) hG_card_eq
    have hcp_card : Nat.card (Group.CentralProduct (le_refl (Subgroup.center W)) hZ_p2 θ) =
        Nat.card H₀ := by
      have hmul := Group.CentralProduct.natCard_centralProduct_mul_natCard
        (le_refl (Subgroup.center W)) hZ_p2 θ
      rw [(isExtraspecialPGroup_iff.mp hW_esp).2.2.2,
        natCard_eq_of_equiv Multiplicative.toAdd, Nat.card_zmod] at hmul
      have hmul' : Nat.card (Group.CentralProduct (le_refl (Subgroup.center W)) hZ_p2 θ) * p =
          (Nat.card W * p) * p := by
        rw [hmul, sq, mul_assoc]
      rw [← hH₀_card] at hmul'
      exact Nat.mul_right_cancel hp.pos hmul'
    let _ := Fintype.ofFinite (Group.CentralProduct (le_refl (Subgroup.center W)) hZ_p2 θ)
    let _ := Fintype.ofFinite H₀
    have hbij : Function.Bijective ψ :=
      (Fintype.bijective_iff_surjective_and_card ψ).mpr
        ⟨hψ_surj, Nat.card_eq_fintype_card.symm.trans (hcp_card.trans Nat.card_eq_fintype_card)⟩
    refine ⟨W, hW_esp, Or.inr ⟨k, θ, ⟨eH₀E.symm.trans
      ((MulEquiv.ofBijective ψ hbij).symm.prodCongr (eEG.symm.trans ePi))⟩, fun ⟨eZ_p2⟩ ↦ ?_⟩⟩
    have hZ_p2_card : Nat.card Z = p ^ 2 := by
      rw [natCard_eq_of_equiv eZ_p2.toEquiv,
        natCard_eq_of_equiv Multiplicative.toAdd, Nat.card_zmod]
    rw [hZ_p2_card] at hZ_card
    have hkeq := Nat.pow_right_injective hp.two_le hZ_card
    omega

end GeneralizedCenterSplit

/-! ### 2. Extending Automorphisms of $\Omega_1(C_{p^2})$ to $C_{p^2}$ -/

section CyclicPrimeSqAut

private def zmodPrimeSqMulUnit (p : ℕ) (u : (ZMod (p ^ 2))ˣ) :
    Multiplicative (ZMod (p ^ 2)) ≃* Multiplicative (ZMod (p ^ 2)) where
  toFun x := Multiplicative.ofAdd (u.val * Multiplicative.toAdd x)
  invFun x := Multiplicative.ofAdd ((u⁻¹).val * Multiplicative.toAdd x)
  left_inv x := Multiplicative.toAdd.injective (by simp [← mul_assoc])
  right_inv x := Multiplicative.toAdd.injective (by simp [← mul_assoc])
  map_mul' x y := Multiplicative.toAdd.injective (by simp [mul_add])

private lemma extendZpowersPrimeSqAut_exists {p : ℕ} [Fact p.Prime]
    (β_Z : ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))))) :
    ∃ u : (ZMod (p ^ 2))ˣ,
      zmodPrimeSqMulUnit p u (Multiplicative.ofAdd (p : ZMod (p ^ 2))) =
        (β_Z ⟨Multiplicative.ofAdd (p : ZMod (p ^ 2)), Subgroup.mem_zpowers _⟩ :
          Multiplicative (ZMod (p ^ 2))) := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  let g₀ : Multiplicative (ZMod (p ^ 2)) := Multiplicative.ofAdd (p : ZMod (p ^ 2))
  let z₀ : Subgroup.zpowers g₀ := ⟨g₀, Subgroup.mem_zpowers g₀⟩
  have hz₀_ne : z₀ ≠ 1 := fun h1 ↦ by
    have hval := congrArg (fun x : Multiplicative (ZMod (p ^ 2)) ↦ (Multiplicative.toAdd x).val)
      (congrArg Subtype.val h1)
    simp only [z₀, g₀, Subgroup.coe_one, toAdd_ofAdd, toAdd_one, ZMod.val_zero, ZMod.val_natCast,
      Nat.mod_eq_of_lt (by nlinarith [hp.one_lt] : p < p ^ 2)] at hval
    exact hp.ne_zero hval
  have hz₁_ne : β_Z z₀ ≠ 1 := (map_ne_one_iff β_Z β_Z.injective).mpr hz₀_ne
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (β_Z z₀).2
  let c : ℕ := (j : ZMod p).val
  have hc_lt : c < p := ZMod.val_lt _
  have hc_ne : c ≠ 0 := fun hc0 ↦ hz₁_ne <| Subtype.ext <| by
    have hdvd_p : (p : ℤ) ∣ j := (ZMod.intCast_zmod_eq_zero_iff_dvd j p).mp
      (ZMod.val_injective p (by simpa [c] using hc0))
    obtain ⟨q, hq⟩ := hdvd_p
    rw [hq] at hj
    rw [← hj, zpow_mul, zpow_natCast]
    have hzp : g₀ ^ p = 1 :=
      Multiplicative.toAdd.injective (by simp [g₀, nsmul_eq_mul, ← sq, ← Nat.cast_pow])
    rw [hzp, one_zpow, Subgroup.coe_one]
  have hcop : Nat.Coprime c (p ^ 2) :=
    (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hc_ne)
      hc_lt)).symm.pow_right 2
  refine ⟨ZMod.unitOfCoprime c hcop, ?_⟩
  have hcast : ((c : ℤ) : ZMod p) = (j : ZMod p) := by simp [c]
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub j (c : ℤ) p).mp hcast.symm
  have hcj : (c : ℤ) = j + (p : ℤ) * q := by linarith
  have hzp : g₀ ^ p = 1 :=
    Multiplicative.toAdd.injective (by simp [g₀, nsmul_eq_mul, ← sq, ← Nat.cast_pow])
  have hpow_c : g₀ ^ c = (β_Z z₀ : Multiplicative (ZMod (p ^ 2))) := by
    rw [← zpow_natCast, hcj, zpow_add, zpow_mul, zpow_natCast, hzp, one_zpow, mul_one, hj]
  change zmodPrimeSqMulUnit p (ZMod.unitOfCoprime c hcop) g₀ =
    (β_Z z₀ : Multiplicative (ZMod (p ^ 2)))
  rw [← hpow_c]
  dsimp only [zmodPrimeSqMulUnit, MulEquiv.coe_mk, Equiv.coe_fn_mk, g₀]
  refine Multiplicative.toAdd.injective ?_
  simp only [toAdd_ofAdd, toAdd_pow, nsmul_eq_mul, ZMod.coe_unitOfCoprime, mul_comm]

private noncomputable def extendZpowersPrimeSqAut {p : ℕ} [Fact p.Prime]
    (β_Z : ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))))) :
    Multiplicative (ZMod (p ^ 2)) ≃* Multiplicative (ZMod (p ^ 2)) :=
  zmodPrimeSqMulUnit p (Classical.choose (extendZpowersPrimeSqAut_exists β_Z))

private lemma mulEquiv_zpowers_zpow {A : Type*} [Group A] (a : A)
    (β : Subgroup.zpowers a ≃* Subgroup.zpowers a) (m : ℤ) :
    (β ⟨a ^ m, Subgroup.mem_zpowers_iff.mpr ⟨m, rfl⟩⟩ : A) =
      ((β ⟨a, Subgroup.mem_zpowers a⟩ : Subgroup.zpowers a) : A) ^ m := by
  let z₀ : Subgroup.zpowers a := ⟨a, Subgroup.mem_zpowers a⟩
  refine Int.induction_on m ?_ ?_ ?_
  · have h1 : (⟨a ^ (0 : ℤ), Subgroup.mem_zpowers_iff.mpr ⟨(0 : ℤ), rfl⟩⟩ :
        Subgroup.zpowers a) = 1 := Subtype.ext (zpow_zero a)
    rw [h1, β.map_one, Subgroup.coe_one, zpow_zero]
  · intro i ih
    have hsucc : (⟨a ^ ((i : ℤ) + 1), Subgroup.mem_zpowers_iff.mpr ⟨(i : ℤ) + 1, rfl⟩⟩ :
        Subgroup.zpowers a) =
        ⟨a ^ (i : ℤ), Subgroup.mem_zpowers_iff.mpr ⟨(i : ℤ), rfl⟩⟩ * z₀ :=
      Subtype.ext (zpow_add_one a (i : ℤ))
    rw [hsucc, β.map_mul, Subgroup.coe_mul, ih, zpow_add_one]
  · intro i ih
    have hpred : (⟨a ^ (-(i : ℤ) - 1), Subgroup.mem_zpowers_iff.mpr ⟨-(i : ℤ) - 1, rfl⟩⟩ :
        Subgroup.zpowers a) =
        ⟨a ^ (-(i : ℤ)), Subgroup.mem_zpowers_iff.mpr ⟨-(i : ℤ), rfl⟩⟩ * z₀⁻¹ :=
      Subtype.ext (zpow_sub_one a (-(i : ℤ)))
    rw [hpred, β.map_mul, β.map_inv, Subgroup.coe_mul, Subgroup.coe_inv, ih, zpow_sub_one]

private lemma extendZpowersPrimeSqAut_apply_gen {p : ℕ} [Fact p.Prime]
    (β_Z : ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))))) :
    extendZpowersPrimeSqAut β_Z (Multiplicative.ofAdd (p : ZMod (p ^ 2))) =
      (β_Z ⟨Multiplicative.ofAdd (p : ZMod (p ^ 2)), Subgroup.mem_zpowers _⟩ :
        Multiplicative (ZMod (p ^ 2))) :=
  Classical.choose_spec (extendZpowersPrimeSqAut_exists β_Z)

attribute [local irreducible] extendZpowersPrimeSqAut in
private lemma extendZpowersPrimeSqAut_spec {p : ℕ} [Fact p.Prime]
    (β_Z : ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))) ≃*
      ↥(Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))))
    (z : Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2)))) :
    extendZpowersPrimeSqAut β_Z (z : Multiplicative (ZMod (p ^ 2))) =
      (β_Z z : Multiplicative (ZMod (p ^ 2))) := by
  let g₀ : Multiplicative (ZMod (p ^ 2)) := Multiplicative.ofAdd (p : ZMod (p ^ 2))
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp z.2
  have hz_mk : z = ⟨g₀ ^ k, Subgroup.mem_zpowers_iff.mpr ⟨k, rfl⟩⟩ :=
    Subtype.ext hk.symm
  have hext_k : extendZpowersPrimeSqAut β_Z (g₀ ^ k) =
      (extendZpowersPrimeSqAut β_Z g₀) ^ k :=
    map_zpow (extendZpowersPrimeSqAut β_Z) g₀ k
  rw [← hk, hext_k, hz_mk, mulEquiv_zpowers_zpow g₀ β_Z k, extendZpowersPrimeSqAut_apply_gen]

end CyclicPrimeSqAut

/-! ### 3. Classification of Almost & Generalized Extraspecial $p$-Groups (`Lemma 2.1(ii)-(iii)`) -/

section Lemma2_1_ii_iii

/-- **`Lemma 2.1(ii)`** for $p = 2$ (`main.tex` line 116): every finite almost extraspecial
$2$-group $G$ has order $2^{2n+2}$ for some $n \ge 1$ and $G \simeq_* D_8^{\circ n} \circ C_4$. -/
theorem lemma_2_1_ii_two {G : Type*} [Group G] [Finite G] (hG : IsAlmostExtraspecialPGroup 2 G) :
    ∃ n ≥ 1, Nat.card G = 2 ^ (2 * n + 2) ∧ Nonempty (G ≃* D8PowC4 n) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hgen : IsGeneralizedExtraspecialPGroup 2 G := hG.isGeneralizedExtraspecialPGroup
  obtain ⟨eZ⟩ := (isAlmostExtraspecialPGroup_iff.mp hG).2.2.2.2
  obtain ⟨W, hW_esp, hsplit⟩ := exists_center_split_of_isGeneralizedExtraspecialPGroup hgen
  rcases hsplit with ⟨k, ⟨eProd⟩⟩ | ⟨k, θ, ⟨eProd⟩, hk0⟩
  · exfalso
    have hZW_card := (isExtraspecialPGroup_iff.mp hW_esp).2.2.2
    let _ := Fintype.ofFinite ↥(Subgroup.center W)
    have hexp_Z2 : ∀ z : Subgroup.center G, z ^ 2 = 1 := fun z ↦ by
      apply Subtype.ext; apply eProd.injective
      rw [Subgroup.coe_pow, Subgroup.coe_one, map_pow, map_one]
      have h1 : ((eProd z.1) ^ 2).1 = 1 := by
        change (eProd z.1).1 ^ 2 = 1
        have hw_mem : (eProd z.1).1 ∈ Subgroup.center W :=
          Subgroup.mem_center_iff.mpr fun w ↦ by
            obtain ⟨g, hg⟩ := eProd.surjective (w, 1)
            have hcomm := congrArg (fun u : W × (Fin k → Multiplicative (ZMod 2)) ↦ u.1)
              (congrArg eProd (Subgroup.mem_center_iff.mp z.2 g))
            simpa [hg] using hcomm
        have hw2 : (⟨(eProd z.1).1, hw_mem⟩ : Subgroup.center W) ^
            (Nat.card ↥(Subgroup.center W)) = 1 := by
          rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
        rw [hZW_card] at hw2
        exact congrArg Subtype.val hw2
      have h2 : ((eProd z.1) ^ 2).2 = 1 := by
        change (eProd z.1).2 ^ 2 = 1
        funext i; exact Multiplicative.toAdd.injective (by
          simp [nsmul_eq_mul, CharTwo.two_eq_zero])
      exact Prod.ext h1 h2
    have heZ_ord : orderOf (Multiplicative.ofAdd (1 : ZMod 4)) = 4 := by
      refine orderOf_eq_of_pow_and_pow_div_prime
        (Multiplicative.toAdd.injective (by
          change (4 : ℕ) • (1 : ZMod 4) = 0; decide))
        fun q hq hdvd ↦ ?_
      rcases (Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp
        (hq.dvd_of_dvd_pow (show q ∣ 2 ^ 2 from hdvd)) with rfl
      intro h
      have hval := congrArg
        (fun x : Multiplicative (ZMod 4) ↦ (Multiplicative.toAdd x).val) h
      exact absurd hval (by decide)
    have hz1 := hexp_Z2 (eZ.symm (Multiplicative.ofAdd (1 : ZMod 4)))
    have hcontra : (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 = 1 := by
      have := congrArg eZ hz1; simpa using this
    rw [← orderOf_dvd_iff_pow_eq_one, heZ_ord] at hcontra; omega
  · have hk : k = 0 := hk0 ⟨eZ⟩
    subst hk
    obtain ⟨n, hn, hW_card, hW_cases⟩ := lemma_2_1_i_two hW_esp
    have hZ4 : Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ≤
        Subgroup.center (Multiplicative (ZMod 4)) := by rw [Subgroup.center_eq_top]; exact le_top
    let eDrop0 : Group.CentralProduct (le_refl (Subgroup.center W)) hZ4 θ ×
        (Fin 0 → Multiplicative (ZMod 2)) ≃*
        Group.CentralProduct (le_refl (Subgroup.center W)) hZ4 θ :=
      { toFun := fun p ↦ p.1
        invFun := fun a ↦ (a, fun i ↦ Fin.elim0 i)
        left_inv := fun ⟨_, f⟩ ↦ Prod.ext rfl (funext fun i ↦ Fin.elim0 i)
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    have eProd0 : G ≃* Group.CentralProduct (le_refl (Subgroup.center W)) hZ4 θ :=
      eProd.trans eDrop0
    have hcardG : Nat.card G = 2 ^ (2 * n + 2) := by
      have hmul := Group.CentralProduct.natCard_centralProduct_mul_natCard
        (le_refl (Subgroup.center W)) hZ4 θ
      rw [← natCard_eq_of_equiv eProd0.toEquiv, (isExtraspecialPGroup_iff.mp hW_esp).2.2.2,
        hW_card, natCard_eq_of_equiv Multiplicative.toAdd, Nat.card_zmod] at hmul
      have hpow : 2 ^ (2 * n + 1) * 4 = 2 ^ (2 * n + 2) * 2 := by
        rw [show (4 : ℕ) = 2 * 2 by norm_num, pow_succ]; ring
      rw [hpow] at hmul; exact Nat.mul_right_cancel (by decide) hmul
    refine ⟨n, hn, hcardG, ?_⟩
    rcases hW_cases with ⟨⟨eW⟩⟩ | ⟨⟨eW⟩⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [show 1 + m = m + 1 by omega] at eW ⊢
      refine ⟨eProd0.trans ?_⟩
      exact (centralProductMulEquivOfMulEquiv (le_refl _) hZ4 (le_refl _) hZ4 θ eW
        (MulEquiv.refl _) (centerRestrictionMulEquiv eW) (MulEquiv.refl _)
        (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
        (centralProductMulEquivOfThetaEq (le_refl _) hZ4
          (mulEquiv_eq_of_natCard_eq_two (natCard_zpowers_primeSq 2) _ (d8PowC4StepTheta m)))
    · refine ⟨eProd0.trans ?_⟩
      exact ((centralProductMulEquivOfMulEquiv (le_refl _) hZ4 (le_refl _) hZ4 θ eW
        (MulEquiv.refl _) (centerRestrictionMulEquiv eW) (MulEquiv.refl _)
        (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
        (centralProductMulEquivOfThetaEq (le_refl _) hZ4
          (mulEquiv_eq_of_natCard_eq_two (natCard_zpowers_primeSq 2) _ _))).trans
        (d8PowC4MulEquivD8PowQ8CentralC4 hn).symm

/-- **`Lemma 2.1(ii)`** for odd primes $p \ge 3$ (`main.tex` line 117): every finite almost
extraspecial $p$-group $G$ has order $p^{2n+2}$ for some $n \ge 1$ and
$G \simeq_* He_p^{\circ n} \circ C_{p^2}$. -/
theorem lemma_2_1_ii_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G : Type*} [Group G] [Finite G]
    (hG : IsAlmostExtraspecialPGroup p G) :
    ∃ n ≥ 1, Nat.card G = p ^ (2 * n + 2) ∧ Nonempty (G ≃* HePowCp2 p n) := by
  have hp : p.Prime := Fact.out
  have hgen : IsGeneralizedExtraspecialPGroup p G := hG.isGeneralizedExtraspecialPGroup
  obtain ⟨eZ⟩ := (isAlmostExtraspecialPGroup_iff.mp hG).2.2.2.2
  obtain ⟨W, hW_esp, hsplit⟩ := exists_center_split_of_isGeneralizedExtraspecialPGroup hgen
  rcases hsplit with ⟨k, ⟨eProd⟩⟩ | ⟨k, θ, ⟨eProd⟩, hk0⟩
  · exfalso
    have hZW_card := (isExtraspecialPGroup_iff.mp hW_esp).2.2.2
    let _ := Fintype.ofFinite ↥(Subgroup.center W)
    have hexp_Zp : ∀ z : Subgroup.center G, z ^ p = 1 := fun z ↦ by
      apply Subtype.ext; apply eProd.injective
      rw [Subgroup.coe_pow, Subgroup.coe_one, map_pow, map_one]
      have h1 : ((eProd z.1) ^ p).1 = 1 := by
        change (eProd z.1).1 ^ p = 1
        have hw_mem : (eProd z.1).1 ∈ Subgroup.center W :=
          Subgroup.mem_center_iff.mpr fun w ↦ by
            obtain ⟨g, hg⟩ := eProd.surjective (w, 1)
            have hcomm := congrArg (fun u : W × (Fin k → Multiplicative (ZMod p)) ↦ u.1)
              (congrArg eProd (Subgroup.mem_center_iff.mp z.2 g))
            simpa [hg] using hcomm
        have hwp : (⟨(eProd z.1).1, hw_mem⟩ : Subgroup.center W) ^
            (Nat.card ↥(Subgroup.center W)) = 1 := by
          rw [Nat.card_eq_fintype_card]; exact pow_card_eq_one
        rw [hZW_card] at hwp
        exact congrArg Subtype.val hwp
      have h2 : ((eProd z.1) ^ p).2 = 1 := by
        change (eProd z.1).2 ^ p = 1
        funext i; exact Multiplicative.toAdd.injective (by
          simp [nsmul_eq_mul])
      exact Prod.ext h1 h2
    have heZ_ord : orderOf (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) = p ^ 2 := by
      refine orderOf_eq_of_pow_and_pow_div_prime
        (Multiplicative.toAdd.injective (by
          change (p ^ 2 : ℕ) • (1 : ZMod (p ^ 2)) = 0
          simp [nsmul_eq_mul]))
        fun q hq hdvd ↦ ?_
      have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hdvd)
      rw [hqp]; intro h
      have hdiv : p ^ 2 / p = p := by simpa using Nat.pow_div (by decide : 1 ≤ 2) hp.pos
      have h' : (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) ^ p = 1 := by rwa [hdiv] at h
      have hval := congrArg
        (fun x : Multiplicative (ZMod (p ^ 2)) ↦ (Multiplicative.toAdd x).val) h'
      simp only [toAdd_pow, toAdd_ofAdd, nsmul_eq_mul, mul_one, toAdd_one, ZMod.val_zero,
        ZMod.val_natCast, Nat.mod_eq_of_lt (by nlinarith [hp.one_lt] : p < p ^ 2)] at hval
      exact hp.ne_zero hval
    have hz1 := hexp_Zp (eZ.symm (Multiplicative.ofAdd (1 : ZMod (p ^ 2))))
    have hcontra : (Multiplicative.ofAdd (1 : ZMod (p ^ 2))) ^ p = 1 := by
      have := congrArg eZ hz1; simpa using this
    rw [← orderOf_dvd_iff_pow_eq_one, heZ_ord] at hcontra
    have hle := Nat.le_of_dvd hp.pos hcontra
    nlinarith [hp.two_le]
  · have hk : k = 0 := hk0 ⟨eZ⟩
    subst hk
    obtain ⟨n, hn, hW_card, hW_cases⟩ := lemma_2_1_i_odd hp2 hW_esp
    have hZp2 : Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))) ≤
        Subgroup.center (Multiplicative (ZMod (p ^ 2))) := by
      rw [Subgroup.center_eq_top]; exact le_top
    let eDrop0 : Group.CentralProduct (le_refl (Subgroup.center W)) hZp2 θ ×
        (Fin 0 → Multiplicative (ZMod p)) ≃*
        Group.CentralProduct (le_refl (Subgroup.center W)) hZp2 θ :=
      { toFun := fun p ↦ p.1
        invFun := fun a ↦ (a, fun i ↦ Fin.elim0 i)
        left_inv := fun ⟨_, f⟩ ↦ Prod.ext rfl (funext fun i ↦ Fin.elim0 i)
        right_inv := fun _ ↦ rfl
        map_mul' := fun _ _ ↦ rfl }
    have eProd0 : G ≃* Group.CentralProduct (le_refl (Subgroup.center W)) hZp2 θ :=
      eProd.trans eDrop0
    have hcardG : Nat.card G = p ^ (2 * n + 2) := by
      have hmul := Group.CentralProduct.natCard_centralProduct_mul_natCard
        (le_refl (Subgroup.center W)) hZp2 θ
      rw [← natCard_eq_of_equiv eProd0.toEquiv, (isExtraspecialPGroup_iff.mp hW_esp).2.2.2,
        hW_card, natCard_eq_of_equiv Multiplicative.toAdd, Nat.card_zmod] at hmul
      have hpow : p ^ (2 * n + 1) * p ^ 2 = p ^ (2 * n + 2) * p := by
        rw [sq, ← mul_assoc, ← pow_succ]
      rw [hpow] at hmul; exact Nat.mul_right_cancel hp.pos hmul
    refine ⟨n, hn, hcardG, ?_⟩
    rcases hW_cases with ⟨⟨eW⟩⟩ | ⟨⟨eW⟩⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [show 1 + m = m + 1 by omega] at eW ⊢
      refine ⟨eProd0.trans ?_⟩
      let θ' := (centerRestrictionMulEquiv eW).symm.trans θ
      let β_Z := θ'.symm.trans
        (centerIsoCyclicPrimeSq (isExtraspecialPGroup_hePow (Nat.succ_pos m)))
      exact ((centralProductMulEquivOfMulEquiv (le_refl _) hZp2 (le_refl _) hZp2 θ eW
        (MulEquiv.refl _) (centerRestrictionMulEquiv eW) (MulEquiv.refl _)
        (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
        (centralProductMulEquivOfAutRight (le_refl _) hZp2 θ'
          (extendZpowersPrimeSqAut β_Z) β_Z (extendZpowersPrimeSqAut_spec β_Z))).trans
        (centralProductMulEquivOfThetaEq (le_refl _) hZp2
          (MulEquiv.ext fun z ↦ by dsimp only [β_Z]; simp))
    · refine ⟨eProd0.trans ?_⟩
      let θ' := (centerRestrictionMulEquiv eW).symm.trans θ
      let β_Z := θ'.symm.trans (centerIsoCyclicPrimeSq (isExtraspecialPGroup_modPow hn))
      exact (((centralProductMulEquivOfMulEquiv (le_refl _) hZp2 (le_refl _) hZp2 θ eW
        (MulEquiv.refl _) (centerRestrictionMulEquiv eW) (MulEquiv.refl _)
        (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
        (centralProductMulEquivOfAutRight (le_refl _) hZp2 θ'
          (extendZpowersPrimeSqAut β_Z) β_Z (extendZpowersPrimeSqAut_spec β_Z))).trans
        (centralProductMulEquivOfThetaEq (le_refl _) hZp2
          (MulEquiv.ext fun z ↦ by dsimp only [β_Z]; simp))).trans
        (hePowCp2MulEquivModPowCentralCp2 hp2 hn).symm

/-- **`Lemma 2.1(ii)`** (`main.tex` lines 115–117): every finite almost extraspecial $p$-group $G$
has order $p^{2n+2}$ for some $n \ge 1$, and $G \simeq_* D_8^{\circ n} \circ C_4$ if $p = 2$,
while $G \simeq_* He_p^{\circ n} \circ C_{p^2}$ if $p$ is odd. -/
theorem lemma_2_1_ii {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsAlmostExtraspecialPGroup p G) :
    ∃ n ≥ 1, Nat.card G = p ^ (2 * n + 2) ∧
      (if p = 2 then Nonempty (G ≃* D8PowC4 n) else Nonempty (G ≃* HePowCp2 p n)) := by
  by_cases hp2 : p = 2
  · subst hp2; obtain ⟨n, hn, hc, he⟩ := lemma_2_1_ii_two hG; exact ⟨n, hn, hc, by simpa using he⟩
  · obtain ⟨n, hn, hc, he⟩ := lemma_2_1_ii_odd hp2 hG; exact ⟨n, hn, hc, by simp [hp2, he]⟩

/-- **`Lemma 2.1(iii)`** for $p = 2$ (`main.tex` line 119): every finite generalized extraspecial
$2$-group $G$ is isomorphic to $D_8^{\circ n} \times C_2^k$,
$(D_8^{\circ (n-1)} \circ Q_8) \times C_2^k$, or $(D_8^{\circ n} \circ C_4) \times C_2^k$ for
some integers $n \ge 1, k \ge 0$. -/
theorem lemma_2_1_iii_two {G : Type*} [Group G] [Finite G]
    (hG : IsGeneralizedExtraspecialPGroup 2 G) :
    ∃ (n k : ℕ), 1 ≤ n ∧
      (Nonempty (G ≃* D8Pow n × (Fin k → Multiplicative (ZMod 2))) ∨
       Nonempty (G ≃* D8PowQ8 n × (Fin k → Multiplicative (ZMod 2))) ∨
       Nonempty (G ≃* D8PowC4 n × (Fin k → Multiplicative (ZMod 2)))) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨W, hW_esp, hsplit⟩ := exists_center_split_of_isGeneralizedExtraspecialPGroup hG
  rcases hsplit with ⟨k, ⟨eProd⟩⟩ | ⟨k, θ, ⟨eProd⟩, _⟩
  · obtain ⟨n, hn, _, hW_cases⟩ := lemma_2_1_i_two hW_esp
    refine ⟨n, k, hn, ?_⟩
    rcases hW_cases with ⟨⟨eW⟩⟩ | ⟨⟨eW⟩⟩
    · exact Or.inl ⟨eProd.trans (eW.prodCongr (MulEquiv.refl _))⟩
    · exact Or.inr (Or.inl ⟨eProd.trans (eW.prodCongr (MulEquiv.refl _))⟩)
  · obtain ⟨n, hn, _, hW_cases⟩ := lemma_2_1_i_two hW_esp
    have hZ4 : Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ≤
        Subgroup.center (Multiplicative (ZMod 4)) := by rw [Subgroup.center_eq_top]; exact le_top
    refine ⟨n, k, hn, Or.inr (Or.inr ?_)⟩
    rcases hW_cases with ⟨⟨eW⟩⟩ | ⟨⟨eW⟩⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [show 1 + m = m + 1 by omega] at eW ⊢
      let eWC : Group.CentralProduct (le_refl (Subgroup.center W)) hZ4 θ ≃* D8PowC4 (m + 1) :=
        (centralProductMulEquivOfMulEquiv (le_refl _) hZ4 (le_refl _) hZ4 θ eW
          (MulEquiv.refl _) (centerRestrictionMulEquiv eW) (MulEquiv.refl _)
          (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
          (centralProductMulEquivOfThetaEq (le_refl _) hZ4
            (mulEquiv_eq_of_natCard_eq_two (natCard_zpowers_primeSq 2) _ (d8PowC4StepTheta m)))
      exact ⟨eProd.trans (eWC.prodCongr (MulEquiv.refl _))⟩
    · let eWC : Group.CentralProduct (le_refl (Subgroup.center W)) hZ4 θ ≃* D8PowC4 n :=
        ((centralProductMulEquivOfMulEquiv (le_refl _) hZ4 (le_refl _) hZ4 θ eW
          (MulEquiv.refl _) (centerRestrictionMulEquiv eW) (MulEquiv.refl _)
          (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
          (centralProductMulEquivOfThetaEq (le_refl _) hZ4
            (mulEquiv_eq_of_natCard_eq_two (natCard_zpowers_primeSq 2) _ _))).trans
          (d8PowC4MulEquivD8PowQ8CentralC4 hn).symm
      exact ⟨eProd.trans (eWC.prodCongr (MulEquiv.refl _))⟩

/-- **`Lemma 2.1(iii)`** for odd primes $p \ge 3$ (`main.tex` line 120): every finite generalized
extraspecial $p$-group $G$ is isomorphic to $He_p^{\circ n} \times C_p^k$,
$M_{p^3}^{\circ n} \times C_p^k$, or $(He_p^{\circ n} \circ C_{p^2}) \times C_p^k$ for some
integers $n \ge 1, k \ge 0$. -/
theorem lemma_2_1_iii_odd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G : Type*} [Group G] [Finite G]
    (hG : IsGeneralizedExtraspecialPGroup p G) :
    ∃ (n k : ℕ), 1 ≤ n ∧
      (Nonempty (G ≃* HePow p n × (Fin k → Multiplicative (ZMod p))) ∨
       Nonempty (G ≃* ModPow p n × (Fin k → Multiplicative (ZMod p))) ∨
       Nonempty (G ≃* HePowCp2 p n × (Fin k → Multiplicative (ZMod p)))) := by
  obtain ⟨W, hW_esp, hsplit⟩ := exists_center_split_of_isGeneralizedExtraspecialPGroup hG
  rcases hsplit with ⟨k, ⟨eProd⟩⟩ | ⟨k, θ, ⟨eProd⟩, _⟩
  · obtain ⟨n, hn, _, hW_cases⟩ := lemma_2_1_i_odd hp2 hW_esp
    refine ⟨n, k, hn, ?_⟩
    rcases hW_cases with ⟨⟨eW⟩⟩ | ⟨⟨eW⟩⟩
    · exact Or.inl ⟨eProd.trans (eW.prodCongr (MulEquiv.refl _))⟩
    · exact Or.inr (Or.inl ⟨eProd.trans (eW.prodCongr (MulEquiv.refl _))⟩)
  · obtain ⟨n, hn, _, hW_cases⟩ := lemma_2_1_i_odd hp2 hW_esp
    have hZp2 : Subgroup.zpowers (Multiplicative.ofAdd (p : ZMod (p ^ 2))) ≤
        Subgroup.center (Multiplicative (ZMod (p ^ 2))) := by
      rw [Subgroup.center_eq_top]; exact le_top
    refine ⟨n, k, hn, Or.inr (Or.inr ?_)⟩
    rcases hW_cases with ⟨⟨eW⟩⟩ | ⟨⟨eW⟩⟩
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [show 1 + m = m + 1 by omega] at eW ⊢
      let θ' := (centerRestrictionMulEquiv eW).symm.trans θ
      let β_Z := θ'.symm.trans
        (centerIsoCyclicPrimeSq (isExtraspecialPGroup_hePow (Nat.succ_pos m)))
      let eWC : Group.CentralProduct (le_refl (Subgroup.center W)) hZp2 θ ≃* HePowCp2 p (m + 1) :=
        ((centralProductMulEquivOfMulEquiv (le_refl _) hZp2 (le_refl _) hZp2 θ eW
          (MulEquiv.refl _) (centerRestrictionMulEquiv eW) (MulEquiv.refl _)
          (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
          (centralProductMulEquivOfAutRight (le_refl _) hZp2 θ'
            (extendZpowersPrimeSqAut β_Z) β_Z (extendZpowersPrimeSqAut_spec β_Z))).trans
          (centralProductMulEquivOfThetaEq (le_refl _) hZp2
            (MulEquiv.ext fun z ↦ by dsimp only [β_Z]; simp))
      exact ⟨eProd.trans (eWC.prodCongr (MulEquiv.refl _))⟩
    · let θ' := (centerRestrictionMulEquiv eW).symm.trans θ
      let β_Z := θ'.symm.trans (centerIsoCyclicPrimeSq (isExtraspecialPGroup_modPow hn))
      let eWC : Group.CentralProduct (le_refl (Subgroup.center W)) hZp2 θ ≃* HePowCp2 p n :=
        (((centralProductMulEquivOfMulEquiv (le_refl _) hZp2 (le_refl _) hZp2 θ eW
          (MulEquiv.refl _) (centerRestrictionMulEquiv eW) (MulEquiv.refl _)
          (fun _ ↦ rfl) (fun _ ↦ rfl)).trans
          (centralProductMulEquivOfAutRight (le_refl _) hZp2 θ'
            (extendZpowersPrimeSqAut β_Z) β_Z (extendZpowersPrimeSqAut_spec β_Z))).trans
          (centralProductMulEquivOfThetaEq (le_refl _) hZp2
            (MulEquiv.ext fun z ↦ by dsimp only [β_Z]; simp))).trans
          (hePowCp2MulEquivModPowCentralCp2 hp2 hn).symm
      exact ⟨eProd.trans (eWC.prodCongr (MulEquiv.refl _))⟩

/-- **`Lemma 2.1(iii)`** (`main.tex` lines 118–120): every finite generalized extraspecial
$p$-group $G$ admits integers $n \ge 1, k \ge 0$ matching the three canonical families for
$p = 2$ or odd $p$. -/
theorem lemma_2_1_iii {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [Finite G]
    (hG : IsGeneralizedExtraspecialPGroup p G) :
    ∃ (n k : ℕ), 1 ≤ n ∧
      (if p = 2 then
        Nonempty (G ≃* D8Pow n × (Fin k → Multiplicative (ZMod 2))) ∨
        Nonempty (G ≃* D8PowQ8 n × (Fin k → Multiplicative (ZMod 2))) ∨
        Nonempty (G ≃* D8PowC4 n × (Fin k → Multiplicative (ZMod 2)))
       else
        Nonempty (G ≃* HePow p n × (Fin k → Multiplicative (ZMod p))) ∨
        Nonempty (G ≃* ModPow p n × (Fin k → Multiplicative (ZMod p))) ∨
        Nonempty (G ≃* HePowCp2 p n × (Fin k → Multiplicative (ZMod p)))) := by
  by_cases hp2 : p = 2
  · subst hp2; obtain ⟨n, k, hn, hc⟩ := lemma_2_1_iii_two hG; exact ⟨n, k, hn, by simpa using hc⟩
  · obtain ⟨n, k, hn, hc⟩ := lemma_2_1_iii_odd hp2 hG; exact ⟨n, k, hn, by simp [hp2, hc]⟩

end Lemma2_1_ii_iii

/-! ### 4. Exponent Dichotomy (`Lemma 2.2(i)-(ii)`) -/

section Lemma2_2

private lemma exponent_eq_of_mulEquiv {G₁ G₂ : Type*} [Group G₁] [Group G₂] (e : G₁ ≃* G₂) :
    Monoid.exponent G₁ = Monoid.exponent G₂ :=
  Nat.dvd_antisymm (Monoid.exponent_dvd_of_monoidHom e.toMonoidHom e.injective)
    (Monoid.exponent_dvd_of_monoidHom e.symm.toMonoidHom e.symm.injective)

/-- **`Lemma 2.2(i)`** (`main.tex` line 133): every finite generalized extraspecial $2$-group $G$
satisfies $\exp(G) = 4$. -/
theorem lemma_2_2_i {G : Type*} [Group G] [Finite G] (hG : IsGeneralizedExtraspecialPGroup 2 G) :
    Monoid.exponent G = 4 := by
  obtain ⟨n, k, hn, hcases⟩ := lemma_2_1_iii_two hG
  rcases hcases with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · rw [exponent_eq_of_mulEquiv e]; exact exponent_prod_elemAbelianTwo (exponent_d8Pow hn) k
  · rw [exponent_eq_of_mulEquiv e]; exact exponent_prod_elemAbelianTwo (exponent_d8PowQ8 hn) k
  · rw [exponent_eq_of_mulEquiv e]; exact exponent_prod_elemAbelianTwo (exponent_d8PowC4 hn) k

/-- **`Lemma 2.2(ii)`** (`main.tex` lines 134–135): for a finite generalized extraspecial
$p$-group $G$ with $p$ odd, $\exp(G) = p$ if $G \simeq_* He_p^{\circ n}$ or
$G \simeq_* He_p^{\circ n} \times C_p^k$ ($n \ge 1, k \ge 0$), and $\exp(G) = p^2$ in all other
cases. -/
theorem lemma_2_2_ii {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) {G : Type*} [Group G] [Finite G]
    (hG : IsGeneralizedExtraspecialPGroup p G) :
    (Monoid.exponent G = p ↔
      ∃ (n k : ℕ), 1 ≤ n ∧ Nonempty (G ≃* HePow p n × (Fin k → Multiplicative (ZMod p)))) ∧
    (¬ (∃ (n k : ℕ), 1 ≤ n ∧ Nonempty (G ≃* HePow p n × (Fin k → Multiplicative (ZMod p)))) →
      Monoid.exponent G = p ^ 2) := by
  have hp : p.Prime := Fact.out
  have hne : p ≠ p ^ 2 := fun h ↦ by nlinarith [hp.two_le]
  obtain ⟨n, k, hn, hcases⟩ := lemma_2_1_iii_odd hp2 hG
  have hexp_or : Monoid.exponent G = p ∨ Monoid.exponent G = p ^ 2 := by
    rcases hcases with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · left; rw [exponent_eq_of_mulEquiv e]
      exact exponent_prod_elemAbelian_of_exponent_eq_prime (exponent_hePow hp2 hn) k
    · right; rw [exponent_eq_of_mulEquiv e]
      exact exponent_prod_elemAbelian_of_exponent_eq_prime_sq (exponent_modPow hn) k
    · right; rw [exponent_eq_of_mulEquiv e]
      exact exponent_prod_elemAbelian_of_exponent_eq_prime_sq (exponent_hePowCp2 hn) k
  refine ⟨⟨fun hexp ↦ ?_, ?_⟩, fun hnot ↦ ?_⟩
  · rcases hcases with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact ⟨n, k, hn, ⟨e⟩⟩
    · exfalso; rw [exponent_eq_of_mulEquiv e,
        exponent_prod_elemAbelian_of_exponent_eq_prime_sq (exponent_modPow hn) k] at hexp
      exact hne.symm hexp
    · exfalso; rw [exponent_eq_of_mulEquiv e,
        exponent_prod_elemAbelian_of_exponent_eq_prime_sq (exponent_hePowCp2 hn) k] at hexp
      exact hne.symm hexp
  · rintro ⟨m, l, hm, ⟨e⟩⟩
    rw [exponent_eq_of_mulEquiv e]
    exact exponent_prod_elemAbelian_of_exponent_eq_prime (exponent_hePow hp2 hm) l
  · rcases hexp_or with hp_eq | hp2_eq
    · exfalso; apply hnot
      rcases hcases with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
      · exact ⟨n, k, hn, ⟨e⟩⟩
      · rw [exponent_eq_of_mulEquiv e,
          exponent_prod_elemAbelian_of_exponent_eq_prime_sq (exponent_modPow hn) k] at hp_eq
        exact absurd hp_eq hne.symm
      · rw [exponent_eq_of_mulEquiv e,
          exponent_prod_elemAbelian_of_exponent_eq_prime_sq (exponent_hePowCp2 hn) k] at hp_eq
        exact absurd hp_eq hne.symm
    · exact hp2_eq

end Lemma2_2

end Papers.arxiv_2405_04141

end
