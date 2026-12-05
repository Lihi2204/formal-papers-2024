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
public import Papers.arxiv_2405_08433.TwoGroupExamples
public import PaperLib.GroupTheory.Factorization.CentralProduct
public import PaperLib.GroupTheory.PGroup.Extraspecial
public import PaperLib.GroupTheory.PGroup.MaximalClassTwo
public import PaperLib.GroupTheory.SpecificGroups.PrimeCube

import Mathlib.Tactic

/-!
# Central Product Lifting and Non-Abelian Groups of Order $p^3$

This module formalizes the two main lemmas of Section 3 (`main.tex`,
lines 232–258) of Chiara Nicotera, *"On finite groups in which the twisted conjugacy classes of the
unit element are subgroups"* (`arXiv:2405.08433`), strictly under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

- **Central product lifting (`main.tex:232–239`)**:
  `centralProductLiftAut`, `centralProductLiftAut_mul_apply`,
  `twistedUnitClass_centralProductLiftAut`,
  `exists_aut_not_isTwistedUnitSubgroup_of_centralProduct`, and the canonical-carrier corollary
  `exists_aut_not_isTwistedUnitSubgroup_centralProduct` (reusing `Subgroup.IsInternalCentralProduct`
  from `PaperLib.GroupTheory.Factorization.CentralProduct`).
- **Non-abelian groups of order $p^3$ (`main.tex:241–258`)**:
  `heisenbergAut`, `heisenbergAut_def`, `heisenbergAut_apply`, `heisenbergAut_symm_apply`,
  `heisenbergAut_genU`, `heisenbergAut_genV`, `heisenbergAut_genW`, `heisenbergAut_eqOn_center`,
  `not_isTwistedUnitSubgroup_heisenbergAut`,
  `exists_aut_eqOn_center_not_isTwistedUnitSubgroup_heisenberg`, `modularZeroAut`,
  `modularZeroAut_def`, `modularZeroAut_apply`, `modularZeroAut_genU`, `modularZeroAut_genV`,
  `modularZeroAut_eqOn_center`, `not_isTwistedUnitSubgroup_modularZeroAut`,
  `exists_aut_eqOn_center_not_isTwistedUnitSubgroup_modularZero`,
  `exists_aut_eqOn_center_not_isTwistedUnitSubgroup_of_card_eq_prime_cube`, and
  `not_hasTwistedUnitSubgroupProperty_of_card_eq_prime_cube`.

## Source correspondence

- `main.tex` (Section 3, lines 232–258):
  - Lines 232–239 (central product lifting lemma): `centralProductLiftAut`,
    `twistedUnitClass_centralProductLiftAut`,
    `exists_aut_not_isTwistedUnitSubgroup_of_centralProduct`, and
    `exists_aut_not_isTwistedUnitSubgroup_centralProduct`.
  - Lines 241–258 (order-$p^3$ lemma): `heisenbergAut`, `heisenbergAut_eqOn_center`,
    `not_isTwistedUnitSubgroup_heisenbergAut`, `modularZeroAut`, `modularZeroAut_eqOn_center`,
    `not_isTwistedUnitSubgroup_modularZeroAut`,
    `exists_aut_eqOn_center_not_isTwistedUnitSubgroup_of_card_eq_prime_cube`, and
    `not_hasTwistedUnitSubgroupProperty_of_card_eq_prime_cube`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2405_08433

open scoped commutatorElement

/-! ### 1. Central Product Lifting Lemma (`main.tex:232–239`) -/

section CentralProductLifting

private lemma centralProduct_exists_mul {G : Type*} [Group G] {H K : Subgroup G}
    (hprod : H.IsInternalCentralProduct K) (g : G) :
    ∃ h : H, ∃ k : K, (h : G) * k = g := by
  obtain ⟨h, hh, k, hk, hmul⟩ := hprod.isFactorization.exists_mul_eq g
  exact ⟨⟨h, hh⟩, ⟨k, hk⟩, hmul⟩

private lemma centralProductLift_wellDefined {G : Type*} [Group G] {H K : Subgroup G}
    (φ : MulAut H) (hinf : ∀ z : H, (z : G) ∈ H ⊓ K → φ z = z)
    {h₁ h₂ : H} {k₁ k₂ : K} (heq : (h₁ : G) * k₁ = (h₂ : G) * k₂) :
    (φ h₁ : G) * k₁ = (φ h₂ : G) * k₂ := by
  have hmem : ((h₂⁻¹ * h₁ : H) : G) = (k₂ * k₁⁻¹ : K) := by
    have h1 : (h₂ : G)⁻¹ * ((h₁ : G) * k₁) = (h₂ : G)⁻¹ * ((h₂ : G) * k₂) :=
      congrArg ((h₂ : G)⁻¹ * ·) heq
    have h2 : (h₂ : G)⁻¹ * (h₁ : G) * k₁ = k₂ := by
      simpa only [mul_assoc, inv_mul_cancel_left] using h1
    have h3 : (h₂ : G)⁻¹ * (h₁ : G) = k₂ * (k₁ : G)⁻¹ := eq_mul_inv_of_mul_eq h2
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using h3
  have hoverlap : ((h₂⁻¹ * h₁ : H) : G) ∈ H ⊓ K := by
    refine ⟨(h₂⁻¹ * h₁).2, ?_⟩
    rw [hmem]
    exact (k₂ * k₁⁻¹).2
  have hfix : φ (h₂⁻¹ * h₁) = h₂⁻¹ * h₁ := hinf _ hoverlap
  have hdiff : ((φ h₂ : G)⁻¹ * (φ h₁ : G)) = (k₂ : G) * (k₁ : G)⁻¹ := by
    have hcoe := congrArg Subtype.val hfix
    rw [map_mul, map_inv] at hcoe
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, hmem] using hcoe
  calc (φ h₁ : G) * k₁
      = (φ h₂ : G) * ((φ h₂ : G)⁻¹ * (φ h₁ : G)) * k₁ := by rw [mul_inv_cancel_left]
    _ = (φ h₂ : G) * ((k₂ : G) * (k₁ : G)⁻¹) * k₁ := by rw [hdiff]
    _ = (φ h₂ : G) * k₂ := by rw [mul_assoc, inv_mul_cancel_right]

private noncomputable def centralProductLiftFun {G : Type*} [Group G] {H K : Subgroup G}
    (hprod : H.IsInternalCentralProduct K) (φ : MulAut H) (g : G) : G :=
  let h := Classical.choose (centralProduct_exists_mul hprod g)
  let k := Classical.choose (Classical.choose_spec (centralProduct_exists_mul hprod g))
  (φ h : G) * k

private lemma centralProductLiftFun_mul {G : Type*} [Group G] {H K : Subgroup G}
    (hprod : H.IsInternalCentralProduct K) (φ : MulAut H)
    (hinf : ∀ z : H, (z : G) ∈ H ⊓ K → φ z = z) (h : H) (k : K) :
    centralProductLiftFun hprod φ ((h : G) * k) = (φ h : G) * k := by
  dsimp only [centralProductLiftFun]
  exact centralProductLift_wellDefined φ hinf
    (Classical.choose_spec
      (Classical.choose_spec (centralProduct_exists_mul hprod ((h : G) * k))))

private lemma symm_eqOn_inf_of_eqOn_inf {G : Type*} [Group G] {H K : Subgroup G}
    (φ : MulAut H) (hinf : ∀ z : H, (z : G) ∈ H ⊓ K → φ z = z) :
    ∀ z : H, (z : G) ∈ H ⊓ K → φ.symm z = z := by
  intro z hz
  exact φ.symm_apply_eq.mpr (hinf z hz).symm

private noncomputable def centralProductLiftAutOfInf {G : Type*} [Group G] {H K : Subgroup G}
    (hprod : H.IsInternalCentralProduct K) (φ : MulAut H)
    (hinf : ∀ z : H, (z : G) ∈ H ⊓ K → φ z = z) : MulAut G where
  toFun := centralProductLiftFun hprod φ
  invFun := centralProductLiftFun hprod φ.symm
  left_inv g := by
    obtain ⟨h, k, rfl⟩ := centralProduct_exists_mul hprod g
    rw [centralProductLiftFun_mul hprod φ hinf,
      centralProductLiftFun_mul hprod φ.symm (symm_eqOn_inf_of_eqOn_inf φ hinf),
      φ.symm_apply_apply]
  right_inv g := by
    obtain ⟨h, k, rfl⟩ := centralProduct_exists_mul hprod g
    rw [centralProductLiftFun_mul hprod φ.symm (symm_eqOn_inf_of_eqOn_inf φ hinf),
      centralProductLiftFun_mul hprod φ hinf, φ.apply_symm_apply]
  map_mul' g₁ g₂ := by
    obtain ⟨h₁, k₁, rfl⟩ := centralProduct_exists_mul hprod g₁
    obtain ⟨h₂, k₂, rfl⟩ := centralProduct_exists_mul hprod g₂
    have hc₁ : (k₁ : G) * (h₂ : G) = (h₂ : G) * k₁ :=
      (hprod.commute_of_mem h₂.2 k₁.2).symm.eq
    have hc₂ : (k₁ : G) * (φ h₂ : G) = (φ h₂ : G) * k₁ :=
      (hprod.commute_of_mem (φ h₂).2 k₁.2).symm.eq
    have hprod_mul :
        ((h₁ : G) * k₁) * ((h₂ : G) * k₂) = ((h₁ * h₂ : H) : G) * (k₁ * k₂ : K) := by
      simp only [Subgroup.coe_mul, mul_assoc]
      rw [← mul_assoc (k₁ : G) (h₂ : G) k₂, hc₁, mul_assoc]
    rw [hprod_mul, centralProductLiftFun_mul hprod φ hinf,
      centralProductLiftFun_mul hprod φ hinf, centralProductLiftFun_mul hprod φ hinf]
    simp only [map_mul, Subgroup.coe_mul, mul_assoc]
    rw [← mul_assoc (k₁ : G) (φ h₂ : G) k₂, hc₂, mul_assoc]

private lemma twistedUnitClass_centralProductLiftAutOfInf {G : Type*} [Group G]
    {H K : Subgroup G} (hprod : H.IsInternalCentralProduct K) (φ : MulAut H)
    (hinf : ∀ z : H, (z : G) ∈ H ⊓ K → φ z = z) :
    twistedUnitClass (centralProductLiftAutOfInf hprod φ hinf).toMonoidHom =
      Set.image H.subtype (twistedUnitClass φ.toMonoidHom) := by
  ext y
  rw [mem_twistedUnitClass_iff, Set.mem_image]
  refine ⟨?_, ?_⟩
  · rintro ⟨g, rfl⟩
    obtain ⟨h, k, rfl⟩ := centralProduct_exists_mul hprod g
    refine ⟨h⁻¹ * φ h, inv_mul_apply_mem_twistedUnitClass φ.toMonoidHom h, ?_⟩
    have hcomm : ((h⁻¹ * φ h : H) : G) * (k : G) = (k : G) * ((h⁻¹ * φ h : H) : G) :=
      (hprod.commute_of_mem (h⁻¹ * φ h).2 k.2).eq
    symm
    change ((h : G) * k)⁻¹ * centralProductLiftAutOfInf hprod φ hinf ((h : G) * k) =
      ((h⁻¹ * φ h : H) : G)
    have heval :
        centralProductLiftAutOfInf hprod φ hinf ((h : G) * k) = (φ h : G) * k :=
      centralProductLiftFun_mul hprod φ hinf h k
    rw [heval, mul_inv_rev]
    calc (k : G)⁻¹ * (h : G)⁻¹ * ((φ h : G) * k)
        = (k : G)⁻¹ * (((h⁻¹ * φ h : H) : G) * k) := by
            simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
      _ = (k : G)⁻¹ * ((k : G) * ((h⁻¹ * φ h : H) : G)) := by rw [hcomm]
      _ = ((h⁻¹ * φ h : H) : G) := by rw [inv_mul_cancel_left]
  · rintro ⟨y', hy', rfl⟩
    rw [mem_twistedUnitClass_iff] at hy'
    obtain ⟨h, rfl⟩ := hy'
    refine ⟨h, ?_⟩
    have h1 : (h : G) = (h : G) * ((1 : K) : G) := by simp
    change (h : G)⁻¹ * centralProductLiftAutOfInf hprod φ hinf (h : G) =
      ((h⁻¹ * φ h : H) : G)
    have heval :
        centralProductLiftAutOfInf hprod φ hinf ((h : G) * ((1 : K) : G)) =
          (φ h : G) * ((1 : K) : G) :=
      centralProductLiftFun_mul hprod φ hinf h 1
    conv_lhs => rhs; rw [h1, heval]
    simp

/-- Extend an automorphism `φ : MulAut H` fixing `Z(G)` pointwise to `MulAut G` on an internal
central product `H.IsInternalCentralProduct K` via `(h * k) ↦ φ h * k` (`main.tex:236–238`). -/
noncomputable def centralProductLiftAut {G : Type*} [Group G] {H K : Subgroup G}
    (hprod : H.IsInternalCentralProduct K) (φ : MulAut H)
    (hZ : ∀ z : H, (z : G) ∈ Subgroup.center G → φ z = z) : MulAut G :=
  centralProductLiftAutOfInf hprod φ fun z hz ↦ hZ z (hprod.inf_le_center hz)

/-- Evaluation of `centralProductLiftAut` on a factored element `(h : G) * k` (`main.tex:237`). -/
@[simp, grind =]
theorem centralProductLiftAut_mul_apply {G : Type*} [Group G] {H K : Subgroup G}
    (hprod : H.IsInternalCentralProduct K) (φ : MulAut H)
    (hZ : ∀ z : H, (z : G) ∈ Subgroup.center G → φ z = z) (h : H) (k : K) :
    centralProductLiftAut hprod φ hZ ((h : G) * k) = (φ h : G) * k :=
  centralProductLiftFun_mul hprod φ (fun z hz ↦ hZ z (hprod.inf_le_center hz)) h k

/-- Twisted-unit class of `centralProductLiftAut` coincides with the image of `twistedUnitClass φ`
in `G` (`main.tex:238`). -/
theorem twistedUnitClass_centralProductLiftAut {G : Type*} [Group G] {H K : Subgroup G}
    (hprod : H.IsInternalCentralProduct K) (φ : MulAut H)
    (hZ : ∀ z : H, (z : G) ∈ Subgroup.center G → φ z = z) :
    twistedUnitClass (centralProductLiftAut hprod φ hZ).toMonoidHom =
      Set.image H.subtype (twistedUnitClass φ.toMonoidHom) :=
  twistedUnitClass_centralProductLiftAutOfInf hprod φ (fun z hz ↦ hZ z (hprod.inf_le_center hz))

/-- **Central product lifting lemma** (`main.tex:232–239`): if `G` is the internal central product
of subgroups `H` and `K`, and `φ : MulAut H` fixes `Z(G)` pointwise with `[H, φ] ≰ H`, then
there exists `Φ : MulAut G` with `[G, Φ] ≰ G`. -/
theorem exists_aut_not_isTwistedUnitSubgroup_of_centralProduct
    {G : Type*} [Group G] {H K : Subgroup G}
    (hprod : H.IsInternalCentralProduct K) (φ : MulAut H)
    (hZ : ∀ z : H, (z : G) ∈ Subgroup.center G → φ z = z)
    (hnot : ¬ IsTwistedUnitSubgroup φ.toMonoidHom) :
    ∃ Φ : MulAut G, ¬ IsTwistedUnitSubgroup Φ.toMonoidHom := by
  refine ⟨centralProductLiftAut hprod φ hZ, fun hsub ↦ hnot ?_⟩
  rw [isTwistedUnitSubgroup_def] at hsub ⊢
  obtain ⟨L, hL⟩ := hsub
  refine ⟨L.comap H.subtype, ?_⟩
  ext x
  rw [SetLike.mem_coe, Subgroup.mem_comap, ← SetLike.mem_coe, hL,
    twistedUnitClass_centralProductLiftAut, Set.mem_image]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ H.subtype_injective hyx ▸ hy, fun hx ↦ ⟨x, hx, rfl⟩⟩

/-- Canonical-carrier corollary for the external central product `_root_.Group.CentralProduct`
(`PaperLib.GroupTheory.PGroup.Extraspecial`): any `φ : MulAut G₁` fixing `Z₁` pointwise with
`[G₁, φ] ≰ G₁` induces `Φ : MulAut (_root_.Group.CentralProduct hZ₁ hZ₂ θ)` with
`[G, Φ] ≰ G`. -/
theorem exists_aut_not_isTwistedUnitSubgroup_centralProduct
    {G₁ G₂ : Type*} [Group G₁] [Group G₂] {Z₁ : Subgroup G₁} {Z₂ : Subgroup G₂}
    (hZ₁ : Z₁ ≤ Subgroup.center G₁) (hZ₂ : Z₂ ≤ Subgroup.center G₂) (θ : Z₁ ≃* Z₂)
    (φ : MulAut G₁) (hfix : ∀ z ∈ Z₁, φ z = z)
    (hnot : ¬ IsTwistedUnitSubgroup φ.toMonoidHom) :
    ∃ Φ : MulAut (_root_.Group.CentralProduct hZ₁ hZ₂ θ),
      ¬ IsTwistedUnitSubgroup Φ.toMonoidHom := by
  let e : G₁ ≃* (_root_.Group.CentralProduct.inl hZ₁ hZ₂ θ).range :=
    MonoidHom.ofInjective (_root_.Group.CentralProduct.inl_injective hZ₁ hZ₂ θ)
  let hprod := _root_.Group.CentralProduct.isInternalCentralProduct_inl_range_inr_range hZ₁ hZ₂ θ
  let φH : MulAut (_root_.Group.CentralProduct.inl hZ₁ hZ₂ θ).range := MulAut.congr e φ
  have hinf :
      ∀ z : (_root_.Group.CentralProduct.inl hZ₁ hZ₂ θ).range,
        (z : _root_.Group.CentralProduct hZ₁ hZ₂ θ) ∈
          (_root_.Group.CentralProduct.inl hZ₁ hZ₂ θ).range ⊓
            (_root_.Group.CentralProduct.inr hZ₁ hZ₂ θ).range →
          φH z = z := by
    intro z hz
    rw [_root_.Group.CentralProduct.inl_range_inf_inr_range hZ₁ hZ₂ θ, Subgroup.mem_map] at hz
    obtain ⟨w, hw, hwz⟩ := hz
    have hzw : e w = z := Subtype.ext (by
      change _root_.Group.CentralProduct.inl hZ₁ hZ₂ θ w =
        (z : _root_.Group.CentralProduct hZ₁ hZ₂ θ)
      exact hwz)
    rw [← hzw]
    simp [φH, hfix w hw]
  have hnotH : ¬ IsTwistedUnitSubgroup φH.toMonoidHom := by
    intro hsub
    apply hnot
    have he : e.toMonoidHom.comp φ.toMonoidHom = φH.toMonoidHom.comp e.toMonoidHom := by
      ext x
      simp [φH]
    exact (isTwistedUnitSubgroup_congr e he).mpr hsub
  refine ⟨centralProductLiftAutOfInf hprod φH hinf, fun hsub ↦ hnotH ?_⟩
  rw [isTwistedUnitSubgroup_def] at hsub ⊢
  obtain ⟨L, hL⟩ := hsub
  refine ⟨L.comap (_root_.Group.CentralProduct.inl hZ₁ hZ₂ θ).range.subtype, ?_⟩
  ext x
  rw [SetLike.mem_coe, Subgroup.mem_comap, ← SetLike.mem_coe, hL,
    twistedUnitClass_centralProductLiftAutOfInf hprod φH hinf, Set.mem_image]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦
      (_root_.Group.CentralProduct.inl hZ₁ hZ₂ θ).range.subtype_injective hyx ▸ hy,
    fun hx ↦ ⟨x, hx, rfl⟩⟩

end CentralProductLifting

/-! ### 2. Non-Abelian Groups of Order $p^3$ (`main.tex:241–258`) -/

section OddPrimeHeisenberg

private lemma two_mul_inv_zmod {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := by
  have hp : p.Prime := Fact.out
  have h2 : (2 : ZMod p) ≠ 0 := fun h ↦ by
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have h2le := hp.two_le
    omega
  exact mul_inv_cancel₀ h2

/-- Center-fixing automorphism of `TauCeti.HeisenbergGroup (ZMod p)` for an odd prime `p` sending
`genU p ↦ genU p`, `genV p ↦ genV p * genU p`, and `genW p ↦ genW p` (`main.tex:248–251`). -/
def heisenbergAut (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    MulAut (TauCeti.HeisenbergGroup (ZMod p)) where
  toFun a := ⟨a.x, a.x + a.y, a.z + a.x * (a.x + 1) * (2 : ZMod p)⁻¹⟩
  invFun a := ⟨a.x, a.y - a.x, a.z - a.x * (a.x + 1) * (2 : ZMod p)⁻¹⟩
  left_inv a := by
    ext <;> simp
  right_inv a := by
    ext <;> simp
  map_mul' a b := by
    have h2 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := two_mul_inv_zmod hp2
    ext <;> simp only [TauCeti.HeisenbergGroup.mul_x, TauCeti.HeisenbergGroup.mul_y,
      TauCeti.HeisenbergGroup.mul_z]
    · ring
    · calc a.z + b.z + a.x * b.y + (a.x + b.x) * (a.x + b.x + 1) * (2 : ZMod p)⁻¹
          = a.z + b.z + a.x * b.y +
              (a.x * (a.x + 1) + b.x * (b.x + 1) + 2 * (a.x * b.x)) * (2 : ZMod p)⁻¹ := by
              congr 1
              ring
        _ = a.z + a.x * (a.x + 1) * (2 : ZMod p)⁻¹ +
              (b.z + b.x * (b.x + 1) * (2 : ZMod p)⁻¹) +
              a.x * b.y + (2 : ZMod p) * (2 : ZMod p)⁻¹ * (a.x * b.x) := by
              ring
        _ = a.z + a.x * (a.x + 1) * (2 : ZMod p)⁻¹ +
              (b.z + b.x * (b.x + 1) * (2 : ZMod p)⁻¹) + a.x * (b.x + b.y) := by
              rw [h2, one_mul]
              ring

/-- Definitional formula for `heisenbergAut`. -/
theorem heisenbergAut_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (heisenbergAut p hp2 : TauCeti.HeisenbergGroup (ZMod p) →
        TauCeti.HeisenbergGroup (ZMod p)) =
      fun a ↦ ⟨a.x, a.x + a.y, a.z + a.x * (a.x + 1) * (2 : ZMod p)⁻¹⟩ := by
  rfl

/-- Pointwise evaluation of `heisenbergAut p hp2`. -/
@[simp, grind =]
theorem heisenbergAut_apply (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (a : TauCeti.HeisenbergGroup (ZMod p)) :
    heisenbergAut p hp2 a = ⟨a.x, a.x + a.y, a.z + a.x * (a.x + 1) * (2 : ZMod p)⁻¹⟩ := by
  rfl

/-- Pointwise evaluation of `(heisenbergAut p hp2).symm`. -/
@[simp, grind =]
theorem heisenbergAut_symm_apply (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (a : TauCeti.HeisenbergGroup (ZMod p)) :
    (heisenbergAut p hp2).symm a = ⟨a.x, a.y - a.x, a.z - a.x * (a.x + 1) * (2 : ZMod p)⁻¹⟩ := by
  rfl

/-- `heisenbergAut p hp2` fixes `TauCeti.HeisenbergGroup.genU p`. -/
theorem heisenbergAut_genU (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    heisenbergAut p hp2 (TauCeti.HeisenbergGroup.genU p) = TauCeti.HeisenbergGroup.genU p := by
  ext <;> simp

/-- `heisenbergAut p hp2` maps `genV p` to `genV p * genU p`. -/
theorem heisenbergAut_genV (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    heisenbergAut p hp2 (TauCeti.HeisenbergGroup.genV p) =
      TauCeti.HeisenbergGroup.genV p * TauCeti.HeisenbergGroup.genU p := by
  have h2 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := two_mul_inv_zmod hp2
  ext <;> simp [one_add_one_eq_two, h2]

/-- `heisenbergAut p hp2` fixes `TauCeti.HeisenbergGroup.genW p`. -/
theorem heisenbergAut_genW (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    heisenbergAut p hp2 (TauCeti.HeisenbergGroup.genW p) = TauCeti.HeisenbergGroup.genW p := by
  ext <;> simp

/-- `heisenbergAut p hp2` restricts to the identity on `Z(HeisenbergGroup (ZMod p))`
(`main.tex:248`). -/
theorem heisenbergAut_eqOn_center (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∀ w ∈ Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)), heisenbergAut p hp2 w = w := by
  intro w hw
  rw [Subgroup.mem_center_iff] at hw
  have hwu : ⁅w, TauCeti.HeisenbergGroup.genU p⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (hw _).symm
  have hwv : ⁅w, TauCeti.HeisenbergGroup.genV p⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr (hw _).symm
  rw [TauCeti.HeisenbergGroup.commutatorElement_eq] at hwu hwv
  have hwx : w.x = 0 := by
    have hz := congrArg TauCeti.HeisenbergGroup.z hwu
    simpa using hz
  have hwy : w.y = 0 := by
    have hz := congrArg TauCeti.HeisenbergGroup.z hwv
    simpa using hz
  ext <;> simp [hwx, hwy]

/-- `[HeisenbergGroup (ZMod p), heisenbergAut p hp2]` is not a subgroup (`main.tex:249–251`). -/
theorem not_isTwistedUnitSubgroup_heisenbergAut (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ¬ IsTwistedUnitSubgroup (heisenbergAut p hp2).toMonoidHom := by
  intro hsub
  rw [isTwistedUnitSubgroup_def] at hsub
  obtain ⟨K, hK⟩ := hsub
  have h2 : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := two_mul_inv_zmod hp2
  have hgenU : (⟨0, 1, 0⟩ : TauCeti.HeisenbergGroup (ZMod p)) ∈ K := by
    rw [← SetLike.mem_coe, hK, mem_twistedUnitClass_iff]
    refine ⟨TauCeti.HeisenbergGroup.genV p, ?_⟩
    ext <;> simp [one_add_one_eq_two, h2]
  have hsq :
      (⟨0, 1, 0⟩ : TauCeti.HeisenbergGroup (ZMod p)) *
          (⟨0, 1, 0⟩ : TauCeti.HeisenbergGroup (ZMod p)) ∈ K :=
    K.mul_mem hgenU hgenU
  rw [← SetLike.mem_coe, hK, mem_twistedUnitClass_iff] at hsq
  obtain ⟨a, ha⟩ := hsq
  have hay := congrArg TauCeti.HeisenbergGroup.y ha
  have haz := congrArg TauCeti.HeisenbergGroup.z ha
  simp only [TauCeti.HeisenbergGroup.mul_y, TauCeti.HeisenbergGroup.mul_z,
    TauCeti.HeisenbergGroup.inv_x, TauCeti.HeisenbergGroup.inv_y, TauCeti.HeisenbergGroup.inv_z,
    MulEquiv.coe_toMonoidHom, heisenbergAut_apply, add_zero] at hay haz
  have hax : a.x = 2 := by
    rw [one_add_one_eq_two] at hay
    linear_combination hay
  rw [hax] at haz
  have haz0 : -a.z + 2 * a.y + (a.z + 2 * (2 + 1) * (2 : ZMod p)⁻¹) + -2 * (2 + a.y) = 0 := by
    simpa only [zero_mul, add_zero] using haz
  have hneg1 : -(1 : ZMod p) = 0 := by
    calc -(1 : ZMod p)
        = (2 + 1) - 4 := by ring
      _ = (2 : ZMod p) * (2 : ZMod p)⁻¹ * (2 + 1) - 4 := by rw [h2, one_mul]
      _ = -a.z + 2 * a.y + (a.z + 2 * (2 + 1) * (2 : ZMod p)⁻¹) + -2 * (2 + a.y) := by ring
      _ = 0 := haz0
  exact one_ne_zero (neg_eq_zero.mp hneg1)

/-- Every `HeisenbergGroup (ZMod p)` (`p` odd prime) admits a center-fixing automorphism whose
twisted-unit class is not a subgroup (`main.tex:241–251`). -/
theorem exists_aut_eqOn_center_not_isTwistedUnitSubgroup_heisenberg (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) :
    ∃ φ : MulAut (TauCeti.HeisenbergGroup (ZMod p)),
      (∀ z ∈ Subgroup.center (TauCeti.HeisenbergGroup (ZMod p)), φ z = z) ∧
        ¬ IsTwistedUnitSubgroup φ.toMonoidHom :=
  ⟨heisenbergAut p hp2, heisenbergAut_eqOn_center p hp2,
    not_isTwistedUnitSubgroup_heisenbergAut p hp2⟩

end OddPrimeHeisenberg

section OddPrimeModularZero

private lemma modularZero_u'_pow_prime (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (ModularMaximalCyclicGroup.genV p * ModularMaximalCyclicGroup.genU p) ^ p =
      (ModularMaximalCyclicGroup.genU p) ^ p := by
  have hp : p.Prime := Fact.out
  have hodd : Odd p := hp.odd_of_ne_two hp2
  have hl :
      Multiplicative.toAdd
          (ModularMaximalCyclicGroup.genV p * ModularMaximalCyclicGroup.genU p).left =
        ((p + 1 : ℕ) : ZMod (p ^ 2)) := by
    rw [ModularMaximalCyclicGroup.genV_mul_genU]
    have hpow :
        (ModularMaximalCyclicGroup.genU p) ^ (p + 1) =
          SemidirectProduct.inl (Multiplicative.ofAdd ((p + 1 : ℕ) : ZMod (p ^ 2))) := by
      rw [ModularMaximalCyclicGroup.genU_def, ← map_pow]
      congr 1
      exact Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])
    simp [hpow, ModularMaximalCyclicGroup.left_genV]
  rw [ModularMaximalCyclicGroup.pow_of_odd hodd, ModularMaximalCyclicGroup.pow_of_odd hodd, hl,
    ModularMaximalCyclicGroup.left_genU, toAdd_ofAdd, mul_one]
  congr 2
  have hp2_zero : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    rw [← sq, ← Nat.cast_pow, ZMod.natCast_self]
  calc (p : ZMod (p ^ 2)) * ((p + 1 : ℕ) : ZMod (p ^ 2))
      = (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) + (p : ZMod (p ^ 2)) := by
          push_cast
          ring
    _ = (p : ZMod (p ^ 2)) := by rw [hp2_zero, zero_add]

private lemma modularZero_genU_pow_prime_mem_center (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (ModularMaximalCyclicGroup.genU p) ^ p ∈ Subgroup.center (ModularMaximalCyclicGroup p 0) := by
  have hp : p.Prime := Fact.out
  have hpow :
      (ModularMaximalCyclicGroup.genU p) ^ p =
        SemidirectProduct.inl (Multiplicative.ofAdd (p : ZMod (p ^ 2))) := by
    rw [ModularMaximalCyclicGroup.pow_of_odd (hp.odd_of_ne_two hp2),
      ModularMaximalCyclicGroup.left_genU, toAdd_ofAdd, mul_one]
  rw [ModularMaximalCyclicGroup.center_eq_zpowers hp 0, hpow]
  exact Subgroup.mem_zpowers _

private lemma modularZero_u'_relations (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    let u' := ModularMaximalCyclicGroup.genV p * ModularMaximalCyclicGroup.genU p
    let v := ModularMaximalCyclicGroup.genV p
    u' ^ (p ^ 2) = 1 ∧ u' ^ p ≠ 1 ∧ v ^ p = 1 ∧ v * u' = u' ^ (p + 1) * v := by
  let u := ModularMaximalCyclicGroup.genU p
  let v := ModularMaximalCyclicGroup.genV p
  let u' := v * u
  have hu'p : u' ^ p = u ^ p := modularZero_u'_pow_prime p hp2
  have hsq : u' ^ (p ^ 2) = 1 := by
    calc u' ^ (p ^ 2)
        = u' ^ (p * p) := congrArg (u' ^ ·) (sq p)
      _ = (u' ^ p) ^ p := pow_mul u' p p
      _ = (u ^ p) ^ p := by rw [hu'p]
      _ = u ^ (p * p) := (pow_mul u p p).symm
      _ = u ^ (p ^ 2) := congrArg (u ^ ·) (sq p).symm
      _ = 1 := ModularMaximalCyclicGroup.genU_pow_sq p
  have hup : u' ^ p ≠ 1 := by
    rw [hu'p]
    exact ModularMaximalCyclicGroup.genU_pow_prime_ne_one
  have hv : v ^ p = 1 := ModularMaximalCyclicGroup.genV_pow p
  have hcomm : Commute (u ^ p) v :=
    (Subgroup.mem_center_iff.mp (modularZero_genU_pow_prime_mem_center p hp2) v).symm
  have hvu' : v * u' = u' ^ (p + 1) * v := by
    calc v * (v * u)
        = v * (u ^ (p + 1) * v) := by rw [ModularMaximalCyclicGroup.genV_mul_genU]
      _ = v * ((u ^ p * u) * v) := by rw [pow_succ u p]
      _ = (v * u ^ p) * (u * v) := by simp only [mul_assoc]
      _ = (u ^ p * v) * (u * v) := by rw [hcomm.symm.eq]
      _ = u' ^ p * (v * u) * v := by rw [← hu'p]; simp only [mul_assoc]
      _ = (u' ^ p * u') * v := rfl
      _ = u' ^ (p + 1) * v := by rw [← pow_succ u' p]
  exact ⟨hsq, hup, hv, hvu'⟩

/-- Center-fixing automorphism of `ModularMaximalCyclicGroup p 0` for an odd prime `p` sending
`genU p ↦ genV p * genU p` and `genV p ↦ genV p` (`main.tex:255`). -/
noncomputable def modularZeroAut (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    MulAut (ModularMaximalCyclicGroup p 0) :=
  ModularMaximalCyclicGroup.liftMulEquivZero p
    (ModularMaximalCyclicGroup.genV p * ModularMaximalCyclicGroup.genU p)
    (ModularMaximalCyclicGroup.genV p)
    (modularZero_u'_relations p hp2).1
    (modularZero_u'_relations p hp2).2.1
    (modularZero_u'_relations p hp2).2.2.1
    (modularZero_u'_relations p hp2).2.2.2
    (ModularMaximalCyclicGroup.nat_card p 0)

/-- Definitional characterization of `modularZeroAut` as a
`ModularMaximalCyclicGroup.liftMulEquivZero`. -/
theorem modularZeroAut_def (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∃ (hu : (ModularMaximalCyclicGroup.genV p * ModularMaximalCyclicGroup.genU p) ^ (p ^ 2) = 1)
      (hup : (ModularMaximalCyclicGroup.genV p * ModularMaximalCyclicGroup.genU p) ^ p ≠ 1)
      (hv : (ModularMaximalCyclicGroup.genV p) ^ p = 1)
      (hvu : ModularMaximalCyclicGroup.genV p *
          (ModularMaximalCyclicGroup.genV p * ModularMaximalCyclicGroup.genU p) =
        (ModularMaximalCyclicGroup.genV p * ModularMaximalCyclicGroup.genU p) ^ (p + 1) *
          ModularMaximalCyclicGroup.genV p),
      modularZeroAut p hp2 =
        ModularMaximalCyclicGroup.liftMulEquivZero p
          (ModularMaximalCyclicGroup.genV p * ModularMaximalCyclicGroup.genU p)
          (ModularMaximalCyclicGroup.genV p) hu hup hv hvu
          (ModularMaximalCyclicGroup.nat_card p 0) :=
  ⟨_, _, _, _, rfl⟩

/-- Explicit normal-form evaluation of `modularZeroAut p hp2`. -/
theorem modularZeroAut_apply (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (g : ModularMaximalCyclicGroup p 0) :
    modularZeroAut p hp2 g =
      (ModularMaximalCyclicGroup.genV p * ModularMaximalCyclicGroup.genU p) ^
          (Multiplicative.toAdd g.left).val *
        (ModularMaximalCyclicGroup.genV p) ^ (Multiplicative.toAdd g.right).val := by
  exact ModularMaximalCyclicGroup.liftMulEquivZero_apply p _ _ _ _ _ _ _ g

/-- `modularZeroAut p hp2` maps `genU p` to `genV p * genU p`. -/
@[simp, grind =]
theorem modularZeroAut_genU (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    modularZeroAut p hp2 (ModularMaximalCyclicGroup.genU p) =
      ModularMaximalCyclicGroup.genV p * ModularMaximalCyclicGroup.genU p := by
  simp [modularZeroAut]

/-- `modularZeroAut p hp2` fixes `genV p`. -/
@[simp, grind =]
theorem modularZeroAut_genV (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    modularZeroAut p hp2 (ModularMaximalCyclicGroup.genV p) =
      ModularMaximalCyclicGroup.genV p := by
  simp [modularZeroAut]

/-- `modularZeroAut p hp2` restricts to the identity on `Z(ModularMaximalCyclicGroup p 0)`
(`main.tex:255`). -/
theorem modularZeroAut_eqOn_center (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∀ z ∈ Subgroup.center (ModularMaximalCyclicGroup p 0), modularZeroAut p hp2 z = z := by
  have hp : p.Prime := Fact.out
  have hup_eq :
      (ModularMaximalCyclicGroup.genU p) ^ p =
        SemidirectProduct.inl (Multiplicative.ofAdd (p : ZMod (p ^ 2))) := by
    rw [ModularMaximalCyclicGroup.pow_of_odd (hp.odd_of_ne_two hp2),
      ModularMaximalCyclicGroup.left_genU, toAdd_ofAdd, mul_one]
  have hfix :
      modularZeroAut p hp2 ((ModularMaximalCyclicGroup.genU p) ^ p) =
        (ModularMaximalCyclicGroup.genU p) ^ p := by
    rw [map_pow, modularZeroAut_genU, modularZero_u'_pow_prime p hp2]
  intro z hz
  rw [ModularMaximalCyclicGroup.center_eq_zpowers hp 0, Subgroup.mem_zpowers_iff] at hz
  obtain ⟨k, rfl⟩ := hz
  rw [← hup_eq, map_zpow, hfix]

/-- `[ModularMaximalCyclicGroup p 0, modularZeroAut p hp2]` is not a subgroup
(`main.tex:255–256`). -/
theorem not_isTwistedUnitSubgroup_modularZeroAut (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ¬ IsTwistedUnitSubgroup (modularZeroAut p hp2).toMonoidHom := by
  have hp : p.Prime := Fact.out
  let φ := modularZeroAut p hp2
  let u := ModularMaximalCyclicGroup.genU p
  let v := ModularMaximalCyclicGroup.genV p
  have hup_fix : u ^ p ∈ TauCeti.fixedSubgroup φ.toMonoidHom := by
    rw [TauCeti.mem_fixedSubgroup]
    exact modularZeroAut_eqOn_center p hp2 (u ^ p)
      (modularZero_genU_pow_prime_mem_center p hp2)
  have hv_fix : v ∈ TauCeti.fixedSubgroup φ.toMonoidHom := by
    rw [TauCeti.mem_fixedSubgroup]
    exact modularZeroAut_genV p hp2
  have hup_inl :
      u ^ p = SemidirectProduct.inl (Multiplicative.ofAdd (p : ZMod (p ^ 2))) := by
    rw [ModularMaximalCyclicGroup.pow_of_odd (hp.odd_of_ne_two hp2),
      ModularMaximalCyclicGroup.left_genU, toAdd_ofAdd, mul_one]
  let f : ZMod p × ZMod p → ↥(TauCeti.fixedSubgroup φ.toMonoidHom) :=
    fun ⟨i, j⟩ ↦ ⟨(u ^ p) ^ i.val * v ^ j.val,
      mul_mem (pow_mem hup_fix i.val) (pow_mem hv_fix j.val)⟩
  have hf_inj : Function.Injective f := by
    rintro ⟨i₁, j₁⟩ ⟨i₂, j₂⟩ h
    have hval := congrArg Subtype.val h
    dsimp only [f] at hval
    have hmk : ∀ i j : ZMod p,
        (u ^ p) ^ i.val * v ^ j.val =
          ⟨Multiplicative.ofAdd ((i.val * p : ℕ) : ZMod (p ^ 2)), Multiplicative.ofAdd j⟩ := by
      intro i j
      have hi : (u ^ p) ^ i.val =
          SemidirectProduct.inl (Multiplicative.ofAdd ((i.val * p : ℕ) : ZMod (p ^ 2))) := by
        rw [hup_inl, ← map_pow]
        congr 1
        exact Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])
      have hj : v ^ j.val = SemidirectProduct.inr (Multiplicative.ofAdd j) := by
        dsimp only [v]
        rw [ModularMaximalCyclicGroup.genV_def, ← map_pow]
        congr 1
        exact Multiplicative.toAdd.injective (by simp [nsmul_eq_mul])
      rw [hi, hj]
      ext <;> simp
    rw [hmk i₁ j₁, hmk i₂ j₂] at hval
    have hj_eq : j₁ = j₂ := Multiplicative.ofAdd.injective (congrArg SemidirectProduct.right hval)
    have hi_zmod : ((i₁.val * p : ℕ) : ZMod (p ^ 2)) = ((i₂.val * p : ℕ) : ZMod (p ^ 2)) :=
      Multiplicative.ofAdd.injective (congrArg SemidirectProduct.left hval)
    have hdvd : p ^ 2 ∣ i₁.val * p - i₂.val * p := by
      rcases le_total i₂.val i₁.val with hle | hle
      · rw [ZMod.natCast_eq_natCast_iff] at hi_zmod
        have hmod : i₂.val * p ≡ i₁.val * p [MOD p ^ 2] := hi_zmod.symm
        exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right p hle)).mp hmod
      · have hdvd2 : p ^ 2 ∣ i₂.val * p - i₁.val * p := by
          rw [ZMod.natCast_eq_natCast_iff] at hi_zmod
          exact (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right p hle)).mp hi_zmod
        have hlt1 : i₁.val < p := i₁.val_lt
        have hlt2 : i₂.val < p := i₂.val_lt
        rw [← Nat.sub_mul, sq] at hdvd2
        have hdvd1 : p ∣ i₂.val - i₁.val := (Nat.mul_dvd_mul_iff_right hp.pos).mp hdvd2
        have hdiff0 : i₂.val - i₁.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd1 (by omega)
        have heq : i₁.val = i₂.val := by omega
        simp [heq]
    have hi_eq : i₁ = i₂ := by
      have hlt1 : i₁.val < p := i₁.val_lt
      have hlt2 : i₂.val < p := i₂.val_lt
      rcases le_total i₂.val i₁.val with hle | hle
      · rw [← Nat.sub_mul, sq] at hdvd
        have hdvd1 : p ∣ i₁.val - i₂.val := (Nat.mul_dvd_mul_iff_right hp.pos).mp hdvd
        have hdiff0 : i₁.val - i₂.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd1 (by omega)
        exact ZMod.val_injective p (by omega)
      · rw [ZMod.natCast_eq_natCast_iff] at hi_zmod
        have hdvd2 := (Nat.modEq_iff_dvd' (Nat.mul_le_mul_right p hle)).mp hi_zmod
        rw [← Nat.sub_mul, sq] at hdvd2
        have hdvd1 : p ∣ i₂.val - i₁.val := (Nat.mul_dvd_mul_iff_right hp.pos).mp hdvd2
        have hdiff0 : i₂.val - i₁.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd1 (by omega)
        exact ZMod.val_injective p (by omega)
    exact Prod.ext hi_eq hj_eq
  have hfix_ge : p ^ 2 ≤ Nat.card ↥(TauCeti.fixedSubgroup φ.toMonoidHom) := by
    have hc := Nat.card_le_card_of_injective f hf_inj
    simpa [Nat.card_prod, Nat.card_zmod, sq] using hc
  have hcard_fac := natCard_eq_natCard_fixedSubgroup_mul_natCard_twistedUnitClass φ.toMonoidHom
  rw [ModularMaximalCyclicGroup.nat_card p 0] at hcard_fac
  have htw_le : Nat.card ↥(twistedUnitClass φ.toMonoidHom) ≤ p := by
    have hmul : p ^ 2 * Nat.card ↥(twistedUnitClass φ.toMonoidHom) ≤ p ^ 2 * p := by
      calc p ^ 2 * Nat.card ↥(twistedUnitClass φ.toMonoidHom)
          ≤ Nat.card ↥(TauCeti.fixedSubgroup φ.toMonoidHom) *
              Nat.card ↥(twistedUnitClass φ.toMonoidHom) :=
            Nat.mul_le_mul_right _ hfix_ge
        _ = p ^ 3 := hcard_fac.symm
        _ = p ^ 2 * p := by ring
    exact Nat.le_of_mul_le_mul_left hmul (pow_pos hp.pos 2)
  intro hsub
  rw [isTwistedUnitSubgroup_def] at hsub
  obtain ⟨K, hK⟩ := hsub
  have hu_mem : u ^ p * v ∈ K := by
    rw [← SetLike.mem_coe, hK, mem_twistedUnitClass_iff]
    refine ⟨u, ?_⟩
    change u⁻¹ * φ u = u ^ p * v
    rw [modularZeroAut_genU, ModularMaximalCyclicGroup.genV_mul_genU,
      pow_succ (ModularMaximalCyclicGroup.genU p) p]
    change u⁻¹ * (u ^ p * u * v) = u ^ p * v
    have hcomm_inv : Commute u⁻¹ (u ^ p) := (Commute.pow_right (Commute.refl u) p).inv_left
    calc u⁻¹ * (u ^ p * u * v)
        = (u⁻¹ * u ^ p) * u * v := by simp only [mul_assoc]
      _ = (u ^ p * u⁻¹) * u * v := by rw [hcomm_inv.eq]
      _ = u ^ p * v := by simp only [mul_assoc, inv_mul_cancel_left]
  have hzpow_le : Subgroup.zpowers (u ^ p * v) ≤ K := Subgroup.zpowers_le.mpr hu_mem
  have hord_ge : p ≤ orderOf (u ^ p * v) := by
    have hdvd := orderOf_map_dvd SemidirectProduct.rightHom (u ^ p * v)
    have hr :
        SemidirectProduct.rightHom (u ^ p * v) = Multiplicative.ofAdd (1 : ZMod p) := by
      simp [u, v, hup_inl]
    have hord_r : orderOf (Multiplicative.ofAdd (1 : ZMod p)) = p := by
      change addOrderOf (1 : ZMod p) = p
      exact ZMod.addOrderOf_one p
    rw [hr, hord_r] at hdvd
    exact Nat.le_of_dvd (orderOf_pos (u ^ p * v)) hdvd
  have hK_card : Nat.card K = Nat.card ↥(twistedUnitClass φ.toMonoidHom) := by
    rw [← hK]
    rfl
  have hK_eq : Subgroup.zpowers (u ^ p * v) = K :=
    Subgroup.eq_of_le_of_card_ge hzpow_le <| by
      rw [Nat.card_zpowers, hK_card]
      exact htw_le.trans hord_ge
  have hcomm_up_v : Commute (u ^ p) v :=
    (Subgroup.mem_center_iff.mp (modularZero_genU_pow_prime_mem_center p hp2) v).symm
  have hcomm_up_u : Commute (u ^ p) u := Commute.pow_self u p
  have hvu : v * u = (u ^ p) * u * v := by
    change ModularMaximalCyclicGroup.genV p * ModularMaximalCyclicGroup.genU p =
      ModularMaximalCyclicGroup.genU p ^ p * ModularMaximalCyclicGroup.genU p *
        ModularMaximalCyclicGroup.genV p
    rw [ModularMaximalCyclicGroup.genV_mul_genU,
      pow_succ (ModularMaximalCyclicGroup.genU p) p, mul_assoc]
  have hu2_mem : (u ^ p) ^ 3 * v ^ 2 ∈ Subgroup.zpowers (u ^ p * v) := by
    rw [hK_eq, ← SetLike.mem_coe, hK, mem_twistedUnitClass_iff]
    refine ⟨u ^ 2, ?_⟩
    change (u ^ 2)⁻¹ * φ (u ^ 2) = (u ^ p) ^ 3 * v ^ 2
    rw [map_pow, modularZeroAut_genU]
    have hvu_sq : (v * u) ^ 2 = (u ^ p) ^ 3 * u ^ 2 * v ^ 2 := by
      calc (v * u) ^ 2 = (v * u) * (v * u) := sq (v * u)
        _ = ((u ^ p) * u * v) * ((u ^ p) * u * v) := by rw [hvu]
        _ = (u ^ p) * u * (v * (u ^ p)) * u * v := by simp only [mul_assoc]
        _ = (u ^ p) * u * ((u ^ p) * v) * u * v := by rw [hcomm_up_v.symm.eq]
        _ = (u ^ p) * (u * (u ^ p)) * (v * u) * v := by simp only [mul_assoc]
        _ = (u ^ p) * ((u ^ p) * u) * ((u ^ p) * u * v) * v := by rw [hcomm_up_u.symm.eq, hvu]
        _ = (u ^ p) ^ 2 * u * (u ^ p) * u * v ^ 2 := by
              rw [sq (u ^ p), sq v]
              simp only [mul_assoc]
        _ = (u ^ p) ^ 2 * (u * (u ^ p)) * u * v ^ 2 := by simp only [mul_assoc]
        _ = (u ^ p) ^ 2 * ((u ^ p) * u) * u * v ^ 2 := by rw [hcomm_up_u.symm.eq]
        _ = (u ^ p) ^ 3 * u ^ 2 * v ^ 2 := by
              rw [pow_succ (u ^ p) 2, sq u]
              simp only [mul_assoc]
    have hcomm_up3_u2 : Commute ((u ^ p) ^ 3) ((u ^ 2)⁻¹) :=
      ((hcomm_up_u.pow_right 2).inv_right).pow_left 3
    rw [hvu_sq]
    calc (u ^ 2)⁻¹ * ((u ^ p) ^ 3 * u ^ 2 * v ^ 2)
        = ((u ^ 2)⁻¹ * (u ^ p) ^ 3) * u ^ 2 * v ^ 2 := by simp only [mul_assoc]
      _ = ((u ^ p) ^ 3 * (u ^ 2)⁻¹) * u ^ 2 * v ^ 2 := by rw [hcomm_up3_u2.symm.eq]
      _ = (u ^ p) ^ 3 * v ^ 2 := by simp only [mul_assoc, inv_mul_cancel_left]
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.mp hu2_mem
  rw [hcomm_up_v.mul_zpow] at hm
  have hright_m :
      SemidirectProduct.rightHom ((u ^ p) ^ m * v ^ m) =
        SemidirectProduct.rightHom ((u ^ p) ^ 3 * v ^ 2) :=
    congrArg SemidirectProduct.rightHom hm
  have hright_up : SemidirectProduct.rightHom (u ^ p) = 1 := by
    simp [u, hup_inl]
  simp only [map_mul, map_zpow, map_pow, hright_up, one_zpow, one_pow, one_mul] at hright_m
  have hdvd_m : (p : ℤ) ∣ m - 2 := by
    have h1 : (SemidirectProduct.rightHom v) ^ (m - 2) = 1 := by
      rw [zpow_sub, hright_m, zpow_ofNat, mul_inv_cancel]
    have hord_r : orderOf (SemidirectProduct.rightHom v) = p := by
      change addOrderOf (1 : ZMod p) = p
      exact ZMod.addOrderOf_one p
    rw [Int.natCast_dvd, ← hord_r]
    refine orderOf_dvd_of_pow_eq_one ?_
    rcases Int.natAbs_eq (m - 2) with hpos | hneg
    · rw [← zpow_natCast, ← hpos, h1]
    · have hneg' : -(m - 2) = ↑(m - 2).natAbs := by omega
      rw [← zpow_natCast, ← hneg', zpow_neg, h1, inv_one]
  obtain ⟨t, ht⟩ := hdvd_m
  have hm_eq : m = 2 + (p : ℤ) * t := by linarith
  have hup_p : (u ^ p) ^ p = 1 := by
    rw [← pow_mul, ← sq p]
    exact ModularMaximalCyclicGroup.genU_pow_sq p
  have hup_m : (u ^ p) ^ m = (u ^ p) ^ 2 := by
    rw [hm_eq, zpow_add, zpow_mul, zpow_ofNat, zpow_natCast, hup_p, one_zpow, mul_one]
  have hv_m : v ^ m = v ^ 2 := by
    rw [hm_eq, zpow_add, zpow_mul, zpow_ofNat, zpow_natCast,
      ModularMaximalCyclicGroup.genV_pow p, one_zpow, mul_one]
  rw [hup_m, hv_m] at hm
  have hup_sq_cube : (u ^ p) ^ 2 = (u ^ p) ^ 3 := mul_right_cancel hm
  have hup_one : u ^ p = 1 := by
    have h1 : (u ^ p) ^ 2 * 1 = (u ^ p) ^ 2 * (u ^ p) := by
      simpa only [mul_one, pow_succ] using hup_sq_cube
    exact (mul_left_cancel h1).symm
  exact ModularMaximalCyclicGroup.genU_pow_prime_ne_one hup_one

/-- Every `ModularMaximalCyclicGroup p 0` (`p` odd prime) admits a center-fixing automorphism whose
twisted-unit class is not a subgroup (`main.tex:255–256`). -/
theorem exists_aut_eqOn_center_not_isTwistedUnitSubgroup_modularZero (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) :
    ∃ φ : MulAut (ModularMaximalCyclicGroup p 0),
      (∀ z ∈ Subgroup.center (ModularMaximalCyclicGroup p 0), φ z = z) ∧
        ¬ IsTwistedUnitSubgroup φ.toMonoidHom :=
  ⟨modularZeroAut p hp2, modularZeroAut_eqOn_center p hp2,
    not_isTwistedUnitSubgroup_modularZeroAut p hp2⟩

end OddPrimeModularZero

section PrimeCubeMain

private lemma exists_aut_eqOn_center_not_isTwistedUnitSubgroup_of_mulEquiv
    {G H : Type*} [Group G] [Group H] (e : G ≃* H)
    (hH : ∃ ψ : MulAut H, (∀ z ∈ Subgroup.center H, ψ z = z) ∧
      ¬ IsTwistedUnitSubgroup ψ.toMonoidHom) :
    ∃ φ : MulAut G, (∀ z ∈ Subgroup.center G, φ z = z) ∧
      ¬ IsTwistedUnitSubgroup φ.toMonoidHom := by
  obtain ⟨ψ, hψ_center, hψ_not⟩ := hH
  refine ⟨MulAut.congr e.symm ψ, fun z hz ↦ ?_, fun hsub ↦ hψ_not ?_⟩
  · have hez : e z ∈ Subgroup.center H := by
      rw [Subgroup.mem_center_iff] at hz ⊢
      intro y
      obtain ⟨x, rfl⟩ := e.surjective y
      rw [← map_mul, ← map_mul, hz x]
    rw [MulAut.congr_apply, MulEquiv.symm_symm, MulEquiv.trans_apply, MulEquiv.trans_apply,
      hψ_center (e z) hez, MulEquiv.symm_apply_apply]
  · have he : e.toMonoidHom.comp (MulAut.congr e.symm ψ).toMonoidHom =
        ψ.toMonoidHom.comp e.toMonoidHom := by
      ext x
      simp
    exact (isTwistedUnitSubgroup_congr e he).mp hsub

/-- **Non-abelian order-$p^3$ lemma** (`main.tex:241–258`): for any prime `p` and non-abelian
group `G` of order `p^3`, there exists `φ : MulAut G` fixing `Z(G)` pointwise such that
`[G, φ] ≰ G`. -/
theorem exists_aut_eqOn_center_not_isTwistedUnitSubgroup_of_card_eq_prime_cube
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hcard : Nat.card G = p ^ 3) (hnc : ¬ IsMulCommutative G) :
    ∃ φ : MulAut G, (∀ z ∈ Subgroup.center G, φ z = z) ∧
      ¬ IsTwistedUnitSubgroup φ.toMonoidHom := by
  rcases eq_or_ne p 2 with rfl | hp2
  · have hcard8 : Nat.card G = 8 := by simpa using hcard
    rcases (Group.not_isMulCommutative_iff_of_natCard_eq_eight hcard8).mp hnc with hD | hQ
    · obtain ⟨e⟩ := hD
      exact exists_aut_eqOn_center_not_isTwistedUnitSubgroup_of_mulEquiv e
        ⟨dihedralFourAut, dihedralFourAut_eqOn_center, not_isTwistedUnitSubgroup_dihedralFourAut⟩
    · obtain ⟨e⟩ := hQ
      exact exists_aut_eqOn_center_not_isTwistedUnitSubgroup_of_mulEquiv e
        ⟨quaternionTwoAut, quaternionTwoAut_eqOn_center,
          not_isTwistedUnitSubgroup_quaternionTwoAut⟩
  · rcases nonempty_mulEquiv_heisenberg_or_modular_of_card_eq_prime_cube hp2 hcard hnc with
      hH | hM
    · obtain ⟨e⟩ := hH
      exact exists_aut_eqOn_center_not_isTwistedUnitSubgroup_of_mulEquiv e
        (exists_aut_eqOn_center_not_isTwistedUnitSubgroup_heisenberg p hp2)
    · obtain ⟨e⟩ := hM
      exact exists_aut_eqOn_center_not_isTwistedUnitSubgroup_of_mulEquiv e
        (exists_aut_eqOn_center_not_isTwistedUnitSubgroup_modularZero p hp2)

/-- For every prime `p`, no non-abelian group `G` of order `p^3` satisfies
`HasTwistedUnitSubgroupProperty G` (`main.tex:241–258`). -/
theorem not_hasTwistedUnitSubgroupProperty_of_card_eq_prime_cube
    {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (hcard : Nat.card G = p ^ 3) (hnc : ¬ IsMulCommutative G) :
    ¬ HasTwistedUnitSubgroupProperty G := by
  intro h
  rw [hasTwistedUnitSubgroupProperty_iff] at h
  obtain ⟨φ, -, hnot⟩ :=
    exists_aut_eqOn_center_not_isTwistedUnitSubgroup_of_card_eq_prime_cube hcard hnc
  exact hnot (h φ)

end PrimeCubeMain

end Papers.arxiv_2405_08433
