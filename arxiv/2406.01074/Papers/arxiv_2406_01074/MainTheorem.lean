module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akihiro Higashitani, Seiichi Kamada,
   Jin Kosaka and Hirotake Kurihara, "Classification of generalized Alexander quandles",
   arXiv:2406.01074v1 (2024-06-03), https://arxiv.org/abs/2406.01074v1. Original paper copyright
   (c) 2024 the authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.Complement
public import Papers.arxiv_2406_01074.InnerOrbit

/-!
# Classification of Generalized Alexander Quandles

This module formalizes Theorem 1.1, its proof in Section 4, and Theorem 3.2
(`[HK2022, Theorem 1.4]`) of Higashitani, Kamada, Kosaka, and Kurihara, *Classification of
generalized Alexander quandles* (`arXiv:2406.01074v1`).

## Main declarations

* `Papers.arxiv_2406_01074.isComplement_image_of_equivUnderlying`: image of a left transversal for
  `innerOrbitSubgroup ψ` under `equivUnderlying f` is a left transversal for
  `innerOrbitSubgroup ψ'`.
* `Papers.arxiv_2406_01074.equivOfInnerOrbitIso`,
  `Papers.arxiv_2406_01074.equivOfInnerOrbitIso_mk`,
  `Papers.arxiv_2406_01074.equivOfInnerOrbitIso_symm_mk`: explicit quandle isomorphism constructed
  from an automorphism-equivariant isomorphism of inner orbit subgroups and compatible left
  transversals.
* `Papers.arxiv_2406_01074.joyceCosetBot_equiv_iff`,
  `Papers.arxiv_2406_01074.genAlexander_equiv_iff_joyceCosetBot`,
  `Papers.arxiv_2406_01074.genAlexander_equiv_iff`: general isomorphism criterion for generalized
  Alexander quandles without finiteness assumptions.
* `Papers.arxiv_2406_01074.equivUnderlying_mem_fixSubgroup_iff`: preservation of `fixSubgroup`
  under a basepoint-preserving quandle isomorphism.
* `Papers.arxiv_2406_01074.joyceCosetBot_equiv_iff_of_hasP1_hasP2`,
  `Papers.arxiv_2406_01074.genAlexander_equiv_iff_of_hasP1_hasP2`: finite classification criterion
  under properties `(P1)` and `(P2)`.

## Source correspondence

`main.tex` (Theorem 1.1, Theorem 3.2, Section 4):
- Theorem 1.1 (lines 91–104) and Section 4 (lines 313–419):
  `Papers.arxiv_2406_01074.isComplement_image_of_equivUnderlying`,
  `Papers.arxiv_2406_01074.equivOfInnerOrbitIso`,
  `Papers.arxiv_2406_01074.joyceCosetBot_equiv_iff`,
  `Papers.arxiv_2406_01074.genAlexander_equiv_iff`.
- Theorem 3.2 (lines 290–307): `Papers.arxiv_2406_01074.joyceCosetBot_equiv_iff_of_hasP1_hasP2`,
  `Papers.arxiv_2406_01074.genAlexander_equiv_iff_of_hasP1_hasP2`.
-/

@[expose] public section

namespace Papers.arxiv_2406_01074

open Quandle
open scoped Pointwise Quandles

/-! ### Main Characterization Theorem without Finiteness Assumptions -/

section MainTheorem

/-- If `A` is a left transversal for `innerOrbitSubgroup ψ` in `G`, then for any quandle
isomorphism `f : JoyceCoset (⊥ : Subgroup G) ψ ≃◃ JoyceCoset (⊥ : Subgroup G') ψ'`, the image
`equivUnderlying f '' A` is a left transversal for `innerOrbitSubgroup ψ'` in `G'`. -/
theorem isComplement_image_of_equivUnderlying {G G' : Type*} [Group G] [Group G']
    {ψ : MulAut G} {ψ' : MulAut G'}
    (f : JoyceCoset (⊥ : Subgroup G) ψ ≃◃ JoyceCoset (⊥ : Subgroup G') ψ')
    {A : Set G} (hA : Subgroup.IsComplement A (innerOrbitSubgroup ψ)) :
    Subgroup.IsComplement (equivUnderlying f '' A) (innerOrbitSubgroup ψ') := by
  rw [Subgroup.isComplement_iff_existsUnique_inv_mul_mem] at hA ⊢
  intro g'
  obtain ⟨a, ha, ha_uniq⟩ := hA ((equivUnderlying f).symm g')
  refine ⟨⟨equivUnderlying f a.1, ⟨a.1, a.2, rfl⟩⟩, ?_, ?_⟩
  · have hmem : ((equivUnderlying f a.1)⁻¹ *
        equivUnderlying f ((equivUnderlying f).symm g')) ∈ innerOrbitSubgroup ψ' :=
      (equivUnderlying_leftCoset_mem_iff f a.1 ((equivUnderlying f).symm g')).mp ha
    change ((equivUnderlying f a.1)⁻¹ * g') ∈ innerOrbitSubgroup ψ'
    simpa only [(equivUnderlying f).apply_symm_apply] using hmem
  · rintro ⟨_, ⟨b, hb, rfl⟩⟩ hb'
    have hmem : b⁻¹ * (equivUnderlying f).symm g' ∈ innerOrbitSubgroup ψ := by
      rw [equivUnderlying_leftCoset_mem_iff f b ((equivUnderlying f).symm g'),
        (equivUnderlying f).apply_symm_apply]
      exact hb'
    have hba : (⟨b, hb⟩ : A) = a := ha_uniq ⟨b, hb⟩ hmem
    exact Subtype.ext (congrArg (fun x : A ↦ equivUnderlying f x.1) hba)

private noncomputable def equivOfInnerOrbitFun {G G' : Type*} [Group G] [Group G']
    {ψ : MulAut G} {ψ' : MulAut G'}
    (h : innerOrbitSubgroup ψ ≃* innerOrbitSubgroup ψ')
    {A : Set G} {A' : Set G'}
    (hA : Subgroup.IsComplement A (innerOrbitSubgroup ψ))
    (k : A ≃ A') (x : G) : G' :=
  (h ⟨(hA.equiv x).1.1 * (hA.equiv x).2.1 * (hA.equiv x).1.1⁻¹,
    (innerOrbitSubgroup_normal ψ).conj_mem _ (hA.equiv x).2.2 _⟩ : G') *
    (k (hA.equiv x).1).1

private lemma equivOfInnerOrbitFun_mul_left {G G' : Type*} [Group G] [Group G']
    {ψ : MulAut G} {ψ' : MulAut G'}
    (h : innerOrbitSubgroup ψ ≃* innerOrbitSubgroup ψ')
    {A : Set G} {A' : Set G'}
    (hA : Subgroup.IsComplement A (innerOrbitSubgroup ψ))
    (k : A ≃ A') (u : innerOrbitSubgroup ψ) (a : A) :
    equivOfInnerOrbitFun h hA k (u.1 * a.1) = (h u : G') * (k a).1 := by
  let p : innerOrbitSubgroup ψ := ⟨a.1⁻¹ * u.1 * a.1, by
    simpa only [inv_inv] using (innerOrbitSubgroup_normal ψ).conj_mem u.1 u.2 a.1⁻¹⟩
  have heq : hA.equiv (u.1 * a.1) = (a, p) := by
    refine (hA.equiv.eq_symm_apply).mp ?_
    rw [Subgroup.IsComplement.equiv_symm_apply]
    change u.1 * a.1 = a.1 * (a.1⁻¹ * u.1 * a.1)
    group
  have h1 : (hA.equiv (u.1 * a.1)).1 = a := congrArg Prod.fst heq
  have h2 : (hA.equiv (u.1 * a.1)).2 = p := congrArg Prod.snd heq
  have hu_eq : (⟨(hA.equiv (u.1 * a.1)).1.1 * (hA.equiv (u.1 * a.1)).2.1 *
      (hA.equiv (u.1 * a.1)).1.1⁻¹,
      (innerOrbitSubgroup_normal ψ).conj_mem _ (hA.equiv (u.1 * a.1)).2.2 _⟩ :
      innerOrbitSubgroup ψ) = u := by
    apply Subtype.ext
    rw [h1, h2]
    change a.1 * (a.1⁻¹ * u.1 * a.1) * a.1⁻¹ = u.1
    group
  rw [equivOfInnerOrbitFun, hu_eq, h1]

private lemma equivOfInnerOrbitFun_left_inv {G G' : Type*} [Group G] [Group G']
    {ψ : MulAut G} {ψ' : MulAut G'}
    (h : innerOrbitSubgroup ψ ≃* innerOrbitSubgroup ψ')
    {A : Set G} {A' : Set G'}
    (hA : Subgroup.IsComplement A (innerOrbitSubgroup ψ))
    (hA' : Subgroup.IsComplement A' (innerOrbitSubgroup ψ'))
    (k : A ≃ A') (x : G) :
    equivOfInnerOrbitFun h.symm hA' k.symm (equivOfInnerOrbitFun h hA k x) = x := by
  let a : A := (hA.equiv x).1
  let p : innerOrbitSubgroup ψ := (hA.equiv x).2
  let u : innerOrbitSubgroup ψ :=
    ⟨a.1 * p.1 * a.1⁻¹, (innerOrbitSubgroup_normal ψ).conj_mem p.1 p.2 a.1⟩
  have hval : equivOfInnerOrbitFun h hA k x = (h u : G') * (k a).1 := rfl
  rw [hval, equivOfInnerOrbitFun_mul_left h.symm hA' k.symm (h u) (k a),
    MulEquiv.symm_apply_apply, Equiv.symm_apply_apply]
  change a.1 * p.1 * a.1⁻¹ * a.1 = x
  rw [mul_assoc, inv_mul_cancel, mul_one]
  exact hA.equiv_fst_mul_equiv_snd x

private lemma equivOfInnerOrbitFun_gaqOp {G G' : Type*} [Group G] [Group G']
    {ψ : MulAut G} {ψ' : MulAut G'}
    (h : innerOrbitSubgroup ψ ≃* innerOrbitSubgroup ψ')
    (hA_comm : ∀ p, h (restrictInnerAut ψ p) = restrictInnerAut ψ' (h p))
    {A : Set G} {A' : Set G'}
    (hA : Subgroup.IsComplement A (innerOrbitSubgroup ψ))
    (k : A ≃ A')
    (hk : ∀ a : A,
      (h ⟨gaqOp ψ 1 a.1, gaqOp_one_left_mem_innerOrbitSubgroup ψ a.1⟩ : G') =
        gaqOp ψ' 1 (k a).1)
    (x y : G) :
    equivOfInnerOrbitFun h hA k (gaqOp ψ x y) =
      gaqOp ψ' (equivOfInnerOrbitFun h hA k x) (equivOfInnerOrbitFun h hA k y) := by
  let a_x : A := (hA.equiv x).1
  let p_x : innerOrbitSubgroup ψ := (hA.equiv x).2
  let u_x : innerOrbitSubgroup ψ :=
    ⟨a_x.1 * p_x.1 * a_x.1⁻¹, (innerOrbitSubgroup_normal ψ).conj_mem p_x.1 p_x.2 a_x.1⟩
  let a_y : A := (hA.equiv y).1
  let p_y : innerOrbitSubgroup ψ := (hA.equiv y).2
  let u_y : innerOrbitSubgroup ψ :=
    ⟨a_y.1 * p_y.1 * a_y.1⁻¹, (innerOrbitSubgroup_normal ψ).conj_mem p_y.1 p_y.2 a_y.1⟩
  have hx : x = u_x.1 * a_x.1 := by
    have hmul := hA.equiv_fst_mul_equiv_snd x
    change a_x.1 * p_x.1 = x at hmul
    change x = a_x.1 * p_x.1 * a_x.1⁻¹ * a_x.1
    rw [mul_assoc, inv_mul_cancel, mul_one, hmul]
  have hy : y = u_y.1 * a_y.1 := by
    have hmul := hA.equiv_fst_mul_equiv_snd y
    change a_y.1 * p_y.1 = y at hmul
    change y = a_y.1 * p_y.1 * a_y.1⁻¹ * a_y.1
    rw [mul_assoc, inv_mul_cancel, mul_one, hmul]
  let g_x : innerOrbitSubgroup ψ :=
    ⟨gaqOp ψ 1 a_x.1, gaqOp_one_left_mem_innerOrbitSubgroup ψ a_x.1⟩
  let g_y : innerOrbitSubgroup ψ :=
    ⟨gaqOp ψ 1 a_y.1, gaqOp_one_left_mem_innerOrbitSubgroup ψ a_y.1⟩
  let w : innerOrbitSubgroup ψ := u_y * g_y * restrictInnerAut ψ (u_y⁻¹ * u_x) * g_x⁻¹
  have hgaq : gaqOp ψ x y = w.1 * a_x.1 := by
    rw [gaqOp_def, hx, hy]
    change u_y.1 * a_y.1 * ψ ((u_y.1 * a_y.1)⁻¹ * (u_x.1 * a_x.1)) =
      u_y.1 * gaqOp ψ 1 a_y.1 * ψ (u_y.1⁻¹ * u_x.1) * (gaqOp ψ 1 a_x.1)⁻¹ * a_x.1
    simp only [gaqOp_one_left, mul_inv_rev, map_mul, map_inv, inv_inv]
    group
  rw [hgaq, equivOfInnerOrbitFun_mul_left h hA k w a_x]
  have hfx : equivOfInnerOrbitFun h hA k x = (h u_x : G') * (k a_x).1 := rfl
  have hfy : equivOfInnerOrbitFun h hA k y = (h u_y : G') * (k a_y).1 := rfl
  rw [hfx, hfy, gaqOp_def]
  have hw : (h w : G') =
      (h u_y : G') * gaqOp ψ' 1 (k a_y).1 * ψ' ((h u_y : G')⁻¹ * (h u_x : G')) *
        (gaqOp ψ' 1 (k a_x).1)⁻¹ := by
    change (h (u_y * g_y * restrictInnerAut ψ (u_y⁻¹ * u_x) * g_x⁻¹) : G') = _
    simp only [map_mul, map_inv, hA_comm, Subgroup.coe_mul, Subgroup.coe_inv,
      coe_restrictInnerAut_apply]
    dsimp only [g_x, g_y]
    rw [hk a_y, hk a_x]
  rw [hw]
  simp only [gaqOp_one_left, mul_inv_rev, map_mul, map_inv, inv_inv]
  group

/-- Given a group isomorphism `h : innerOrbitSubgroup ψ ≃* innerOrbitSubgroup ψ'` commuting with
the restricted automorphisms, left transversals `A` and `A'`, and a bijection `k : A ≃ A'`
compatible with `h` on `gaqOp · 1 a`, constructs an explicit quandle isomorphism
`JoyceCoset (⊥ : Subgroup G) ψ ≃◃ JoyceCoset (⊥ : Subgroup G') ψ'`. -/
noncomputable def equivOfInnerOrbitIso {G G' : Type*} [Group G] [Group G']
    {ψ : MulAut G} {ψ' : MulAut G'}
    (h : innerOrbitSubgroup ψ ≃* innerOrbitSubgroup ψ')
    (hA_comm : ∀ p, h (restrictInnerAut ψ p) = restrictInnerAut ψ' (h p))
    {A : Set G} {A' : Set G'}
    (hA : Subgroup.IsComplement A (innerOrbitSubgroup ψ))
    (hA' : Subgroup.IsComplement A' (innerOrbitSubgroup ψ'))
    (k : A ≃ A')
    (hk : ∀ a : A,
      (h ⟨gaqOp ψ 1 a.1, gaqOp_one_left_mem_innerOrbitSubgroup ψ a.1⟩ : G') =
        gaqOp ψ' 1 (k a).1) :
    JoyceCoset (⊥ : Subgroup G) ψ ≃◃ JoyceCoset (⊥ : Subgroup G') ψ' where
  toFun q := JoyceCoset.mk (⊥ : Subgroup G') ψ'
    ((h ⟨(hA.equiv (joyceCosetBotEquiv G ψ q)).1.1 *
          (hA.equiv (joyceCosetBotEquiv G ψ q)).2.1 *
          (hA.equiv (joyceCosetBotEquiv G ψ q)).1.1⁻¹,
        (innerOrbitSubgroup_normal ψ).conj_mem _
          (hA.equiv (joyceCosetBotEquiv G ψ q)).2.2 _⟩ : G') *
      (k (hA.equiv (joyceCosetBotEquiv G ψ q)).1).1)
  invFun q' := JoyceCoset.mk (⊥ : Subgroup G) ψ
    ((h.symm ⟨(hA'.equiv (joyceCosetBotEquiv G' ψ' q')).1.1 *
          (hA'.equiv (joyceCosetBotEquiv G' ψ' q')).2.1 *
          (hA'.equiv (joyceCosetBotEquiv G' ψ' q')).1.1⁻¹,
        (innerOrbitSubgroup_normal ψ').conj_mem _
          (hA'.equiv (joyceCosetBotEquiv G' ψ' q')).2.2 _⟩ : G) *
      (k.symm (hA'.equiv (joyceCosetBotEquiv G' ψ' q')).1).1)
  left_inv q := by
    induction q using JoyceCoset.ind with | h x =>
    change JoyceCoset.mk (⊥ : Subgroup G) ψ
      (equivOfInnerOrbitFun h.symm hA' k.symm
        (joyceCosetBotEquiv G' ψ' (JoyceCoset.mk (⊥ : Subgroup G') ψ'
          (equivOfInnerOrbitFun h hA k
            (joyceCosetBotEquiv G ψ (JoyceCoset.mk (⊥ : Subgroup G) ψ x)))))) =
      JoyceCoset.mk (⊥ : Subgroup G) ψ x
    rw [joyceCosetBotEquiv_mk, joyceCosetBotEquiv_mk,
      equivOfInnerOrbitFun_left_inv h hA hA' k x]
  right_inv q' := by
    induction q' using JoyceCoset.ind with | h y =>
    change JoyceCoset.mk (⊥ : Subgroup G') ψ'
      (equivOfInnerOrbitFun h hA k
        (joyceCosetBotEquiv G ψ (JoyceCoset.mk (⊥ : Subgroup G) ψ
          (equivOfInnerOrbitFun h.symm hA' k.symm
            (joyceCosetBotEquiv G' ψ' (JoyceCoset.mk (⊥ : Subgroup G') ψ' y)))))) =
      JoyceCoset.mk (⊥ : Subgroup G') ψ' y
    rw [joyceCosetBotEquiv_mk, joyceCosetBotEquiv_mk]
    congr 1
    simpa only [MulEquiv.symm_symm, Equiv.symm_symm] using
      equivOfInnerOrbitFun_left_inv h.symm hA' hA k.symm y
  map_act' {u v} := by
    induction u using JoyceCoset.ind with | h x =>
    induction v using JoyceCoset.ind with | h y =>
    change JoyceCoset.mk (⊥ : Subgroup G') ψ'
        (equivOfInnerOrbitFun h hA k (joyceCosetBotEquiv G ψ
          (JoyceCoset.mk (⊥ : Subgroup G) ψ x ◃ JoyceCoset.mk (⊥ : Subgroup G) ψ y))) =
      JoyceCoset.mk (⊥ : Subgroup G') ψ' (equivOfInnerOrbitFun h hA k x) ◃
        JoyceCoset.mk (⊥ : Subgroup G') ψ' (equivOfInnerOrbitFun h hA k y)
    rw [mk_bot_act_mk_bot, joyceCosetBotEquiv_mk,
      equivOfInnerOrbitFun_gaqOp h hA_comm hA k hk y x, ← mk_bot_act_mk_bot]

/-- Evaluation of `Quandle.equivOfInnerOrbitIso` on a coset representative. -/
@[simp, grind =] theorem equivOfInnerOrbitIso_mk {G G' : Type*} [Group G] [Group G']
    {ψ : MulAut G} {ψ' : MulAut G'}
    (h : innerOrbitSubgroup ψ ≃* innerOrbitSubgroup ψ')
    (hA_comm : ∀ p, h (restrictInnerAut ψ p) = restrictInnerAut ψ' (h p))
    {A : Set G} {A' : Set G'}
    (hA : Subgroup.IsComplement A (innerOrbitSubgroup ψ))
    (hA' : Subgroup.IsComplement A' (innerOrbitSubgroup ψ'))
    (k : A ≃ A')
    (hk : ∀ a : A,
      (h ⟨gaqOp ψ 1 a.1, gaqOp_one_left_mem_innerOrbitSubgroup ψ a.1⟩ : G') =
        gaqOp ψ' 1 (k a).1)
    (x : G) :
    equivOfInnerOrbitIso h hA_comm hA hA' k hk (JoyceCoset.mk (⊥ : Subgroup G) ψ x) =
      JoyceCoset.mk (⊥ : Subgroup G') ψ'
        ((h ⟨(hA.equiv x).1.1 * (hA.equiv x).2.1 * (hA.equiv x).1.1⁻¹,
          (innerOrbitSubgroup_normal ψ).conj_mem _ (hA.equiv x).2.2 _⟩ : G') *
          (k (hA.equiv x).1).1) :=
  rfl

/-- Evaluation of `(Quandle.equivOfInnerOrbitIso h hA_comm hA hA' k hk).symm` on a coset
representative. -/
@[simp, grind =] theorem equivOfInnerOrbitIso_symm_mk {G G' : Type*} [Group G] [Group G']
    {ψ : MulAut G} {ψ' : MulAut G'}
    (h : innerOrbitSubgroup ψ ≃* innerOrbitSubgroup ψ')
    (hA_comm : ∀ p, h (restrictInnerAut ψ p) = restrictInnerAut ψ' (h p))
    {A : Set G} {A' : Set G'}
    (hA : Subgroup.IsComplement A (innerOrbitSubgroup ψ))
    (hA' : Subgroup.IsComplement A' (innerOrbitSubgroup ψ'))
    (k : A ≃ A')
    (hk : ∀ a : A,
      (h ⟨gaqOp ψ 1 a.1, gaqOp_one_left_mem_innerOrbitSubgroup ψ a.1⟩ : G') =
        gaqOp ψ' 1 (k a).1)
    (y : G') :
    (equivOfInnerOrbitIso h hA_comm hA hA' k hk).symm
        (JoyceCoset.mk (⊥ : Subgroup G') ψ' y) =
      JoyceCoset.mk (⊥ : Subgroup G) ψ
        ((h.symm ⟨(hA'.equiv y).1.1 * (hA'.equiv y).2.1 * (hA'.equiv y).1.1⁻¹,
          (innerOrbitSubgroup_normal ψ').conj_mem _ (hA'.equiv y).2.2 _⟩ : G) *
          (k.symm (hA'.equiv y).1).1) :=
  rfl

/-- Characterization of quandle isomorphism for generalized Alexander quandles
`JoyceCoset (⊥ : Subgroup G) ψ` and `JoyceCoset (⊥ : Subgroup G') ψ'`, with no finiteness
assumptions. -/
theorem joyceCosetBot_equiv_iff {G G' : Type*} [Group G] [Group G']
    (ψ : MulAut G) (ψ' : MulAut G') :
    Nonempty (JoyceCoset (⊥ : Subgroup G) ψ ≃◃ JoyceCoset (⊥ : Subgroup G') ψ') ↔
      ∃ h : innerOrbitSubgroup ψ ≃* innerOrbitSubgroup ψ',
        (∀ p, h (restrictInnerAut ψ p) = restrictInnerAut ψ' (h p)) ∧
        ∃ (A : Set G) (A' : Set G'),
          Subgroup.IsComplement A (innerOrbitSubgroup ψ) ∧
          Subgroup.IsComplement A' (innerOrbitSubgroup ψ') ∧
          ∃ k : A ≃ A', ∀ a : A,
            (h ⟨gaqOp ψ 1 a.1, gaqOp_one_left_mem_innerOrbitSubgroup ψ a.1⟩ : G') =
              gaqOp ψ' 1 (k a).1 := by
  constructor
  · intro hne
    obtain ⟨f, hf⟩ := joyceCosetBot_exists_equiv_one hne
    obtain ⟨A, hA, -⟩ := (innerOrbitSubgroup ψ).exists_isComplement_left 1
    let A' : Set G' := equivUnderlying f '' A
    have hA' : Subgroup.IsComplement A' (innerOrbitSubgroup ψ') :=
      isComplement_image_of_equivUnderlying f hA
    let k : A ≃ A' := Equiv.Set.image (equivUnderlying f) A (equivUnderlying f).injective
    refine ⟨restrictInnerOrbitMulEquiv f hf, restrictInnerOrbitMulEquiv_comm_aut f hf,
      A, A', hA, hA', k, fun a ↦ ?_⟩
    rw [coe_restrictInnerOrbitMulEquiv_apply, equivUnderlying_gaqOp, equivUnderlying_one f hf]
    rfl
  · rintro ⟨h, hA_comm, A, A', hA, hA', k, hk⟩
    exact ⟨equivOfInnerOrbitIso h hA_comm hA hA' k hk⟩

/-- Two generalized Alexander quandles `GenAlexander G ψ` and `GenAlexander G' ψ'` are isomorphic
iff the corresponding coset quandles `JoyceCoset (⊥ : Subgroup G) ψ` and
`JoyceCoset (⊥ : Subgroup G') ψ'` are isomorphic. -/
theorem genAlexander_equiv_iff_joyceCosetBot {G G' : Type*} [Group G] [Group G']
    (ψ : MulAut G) (ψ' : MulAut G') :
    Nonempty (GenAlexander G ψ ≃◃ GenAlexander G' ψ') ↔
      Nonempty (JoyceCoset (⊥ : Subgroup G) ψ ≃◃ JoyceCoset (⊥ : Subgroup G') ψ') :=
  ⟨fun ⟨e⟩ ↦ ⟨((joyceCosetBotEquivGenAlexander G ψ).trans e).trans
      (joyceCosetBotEquivGenAlexander G' ψ').symm⟩,
    fun ⟨e⟩ ↦ ⟨((joyceCosetBotEquivGenAlexander G ψ).symm.trans e).trans
      (joyceCosetBotEquivGenAlexander G' ψ')⟩⟩

/-- Characterization of quandle isomorphism for generalized Alexander quandles
`GenAlexander G ψ` and `GenAlexander G' ψ'`, with no finiteness assumptions. -/
theorem genAlexander_equiv_iff {G G' : Type*} [Group G] [Group G']
    (ψ : MulAut G) (ψ' : MulAut G') :
    Nonempty (GenAlexander G ψ ≃◃ GenAlexander G' ψ') ↔
      ∃ h : innerOrbitSubgroup ψ ≃* innerOrbitSubgroup ψ',
        (∀ p, h (restrictInnerAut ψ p) = restrictInnerAut ψ' (h p)) ∧
        ∃ (A : Set G) (A' : Set G'),
          Subgroup.IsComplement A (innerOrbitSubgroup ψ) ∧
          Subgroup.IsComplement A' (innerOrbitSubgroup ψ') ∧
          ∃ k : A ≃ A', ∀ a : A,
            (h ⟨gaqOp ψ 1 a.1, gaqOp_one_left_mem_innerOrbitSubgroup ψ a.1⟩ : G') =
              gaqOp ψ' 1 (k a).1 :=
  (genAlexander_equiv_iff_joyceCosetBot ψ ψ').trans (joyceCosetBot_equiv_iff ψ ψ')

end MainTheorem

/-! ### Finite Classification under Properties `(P1)` and `(P2)` -/

section FiniteHasP1HasP2

/-- Under a basepoint-preserving quandle isomorphism `f`, `equivUnderlying f` preserves
membership in `fixSubgroup`. -/
theorem equivUnderlying_mem_fixSubgroup_iff {G G' : Type*} [Group G] [Group G']
    {ψ : MulAut G} {ψ' : MulAut G'}
    (f : JoyceCoset (⊥ : Subgroup G) ψ ≃◃ JoyceCoset (⊥ : Subgroup G') ψ')
    (hf : f (JoyceCoset.mk (⊥ : Subgroup G) ψ 1) = JoyceCoset.mk (⊥ : Subgroup G') ψ' 1)
    (g : G) :
    g ∈ fixSubgroup ψ ↔ equivUnderlying f g ∈ fixSubgroup ψ' := by
  simp only [mem_fixSubgroup_iff]
  constructor
  · intro hg
    rw [← equivUnderlying_map_aut f hf, hg]
  · intro hg'
    apply (equivUnderlying f).injective
    rw [equivUnderlying_map_aut f hf, hg']

private def orbitGenMap {G : Type*} [Group G] (ψ : MulAut G) (x : G) :
    innerOrbitSubgroup ψ :=
  ⟨gaqOp ψ 1 x, gaqOp_one_left_mem_innerOrbitSubgroup ψ x⟩

private lemma orbitGenMap_eq_iff {G : Type*} [Group G] (ψ : MulAut G) (x y : G) :
    orbitGenMap ψ x = orbitGenMap ψ y ↔ y⁻¹ * x ∈ fixSubgroup ψ := by
  rw [Subtype.ext_iff]
  change gaqOp ψ 1 x = gaqOp ψ 1 y ↔ ψ (y⁻¹ * x) = y⁻¹ * x
  rw [gaqOp_one_left, gaqOp_one_left]
  constructor
  · intro h
    have h1 : y⁻¹ * (x * ψ x⁻¹) * ψ x = y⁻¹ * (y * ψ y⁻¹) * ψ x := by rw [h]
    have hLHS : y⁻¹ * (x * ψ x⁻¹) * ψ x = y⁻¹ * x := by
      calc y⁻¹ * (x * ψ x⁻¹) * ψ x
          = y⁻¹ * x * (ψ x⁻¹ * ψ x) := by group
        _ = y⁻¹ * x * ψ (x⁻¹ * x) := by rw [← map_mul]
        _ = y⁻¹ * x := by rw [inv_mul_cancel, map_one, mul_one]
    have hRHS : y⁻¹ * (y * ψ y⁻¹) * ψ x = ψ (y⁻¹ * x) := by
      rw [map_mul, map_inv]
      group
    rw [hLHS, hRHS] at h1
    exact h1.symm
  · intro h
    have h1 : y * ψ (y⁻¹ * x) * ψ x⁻¹ = y * (y⁻¹ * x) * ψ x⁻¹ := by rw [h]
    have hLHS : y * ψ (y⁻¹ * x) * ψ x⁻¹ = y * ψ y⁻¹ := by
      calc y * ψ (y⁻¹ * x) * ψ x⁻¹
          = y * ψ y⁻¹ * (ψ x * ψ x⁻¹) := by rw [map_mul]; group
        _ = y * ψ y⁻¹ * ψ (x * x⁻¹) := by rw [← map_mul]
        _ = y * ψ y⁻¹ := by rw [mul_inv_cancel, map_one, mul_one]
    have hRHS : y * (y⁻¹ * x) * ψ x⁻¹ = x * ψ x⁻¹ := by group
    rw [← hLHS, h1, hRHS]

private lemma card_eq_card_range_orbitGenMap_mul_card_fixSubgroup {G : Type*} [Group G]
    (ψ : MulAut G) :
    Nat.card G = Nat.card (Set.range (orbitGenMap ψ)) * Nat.card (fixSubgroup ψ) := by
  have hwell : ∀ x y : G, QuotientGroup.leftRel (fixSubgroup ψ) x y →
      (⟨orbitGenMap ψ x, ⟨x, rfl⟩⟩ : Set.range (orbitGenMap ψ)) =
        ⟨orbitGenMap ψ y, ⟨y, rfl⟩⟩ := fun x y hxy ↦ by
    rw [QuotientGroup.leftRel_apply] at hxy
    exact Subtype.ext ((orbitGenMap_eq_iff ψ y x).mpr hxy).symm
  let qMap : G ⧸ fixSubgroup ψ → Set.range (orbitGenMap ψ) :=
    Quotient.lift (fun x ↦ ⟨orbitGenMap ψ x, ⟨x, rfl⟩⟩) hwell
  have hbij : Function.Bijective qMap := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨z, ⟨x, hx⟩⟩ ↦ ⟨QuotientGroup.mk x, Subtype.ext hx⟩⟩
    induction a using Quotient.inductionOn' with | h x =>
    induction b using Quotient.inductionOn' with | h y =>
    change (⟨orbitGenMap ψ x, ⟨x, rfl⟩⟩ : Set.range (orbitGenMap ψ)) =
      ⟨orbitGenMap ψ y, ⟨y, rfl⟩⟩ at hab
    have heq : orbitGenMap ψ x = orbitGenMap ψ y := congrArg Subtype.val hab
    rw [QuotientGroup.eq]
    exact (orbitGenMap_eq_iff ψ y x).mp heq.symm
  rw [(fixSubgroup ψ).card_eq_card_quotient_mul_card_subgroup,
    Nat.card_congr (Equiv.ofBijective qMap hbij)]

private lemma gaqOp_one_left_mul {G : Type*} [Group G] (ψ : MulAut G) (x p : G) :
    gaqOp ψ 1 (x * p) = (x * gaqOp ψ 1 p * x⁻¹) * gaqOp ψ 1 x := by
  simp only [gaqOp_one_left, mul_inv_rev, map_mul, map_inv]
  group

private lemma innerOrbitSubgroupSq_map_eq {G G' : Type*} [Group G] [Group G']
    {ψ : MulAut G} {ψ' : MulAut G'}
    (h : innerOrbitSubgroup ψ ≃* innerOrbitSubgroup ψ')
    (hcomm : ∀ p, h (restrictInnerAut ψ p) = restrictInnerAut ψ' (h p)) :
    Subgroup.map h.toMonoidHom (innerOrbitSubgroup (restrictInnerAut ψ)) =
      innerOrbitSubgroup (restrictInnerAut ψ') := by
  rw [innerOrbitSubgroup_eq_closure (restrictInnerAut ψ),
    innerOrbitSubgroup_eq_closure (restrictInnerAut ψ'), MonoidHom.map_closure]
  congr 1
  ext q'
  simp only [Set.mem_image, Set.mem_ofPred_eq, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, rfl⟩
    refine ⟨h p, ?_⟩
    simp only [gaqOp_one_left, map_mul, map_inv, hcomm]
  · rintro ⟨p', rfl⟩
    refine ⟨gaqOp (restrictInnerAut ψ) 1 (h.symm p'), ⟨h.symm p', rfl⟩, ?_⟩
    simp only [gaqOp_one_left, map_mul, map_inv, hcomm, MulEquiv.apply_symm_apply]

private lemma orbitGenMap_mul_mk_eq {G : Type*} [Group G] {ψ : MulAut G}
    (hP1 : HasP1 ψ) (x : G) {p : G} (hp : p ∈ innerOrbitSubgroup ψ) :
    (QuotientGroup.mk (orbitGenMap ψ (x * p)) :
        innerOrbitSubgroup ψ ⧸ innerOrbitSubgroup (restrictInnerAut ψ)) =
      QuotientGroup.mk (orbitGenMap ψ x) := by
  rw [hasP1_def] at hP1
  have hmemSq : x * gaqOp ψ 1 p * x⁻¹ ∈ innerOrbitSubgroupSq ψ :=
    hP1.conj_mem _ (gaqOp_one_left_mem_innerOrbitSubgroupSq ψ hp) x
  obtain ⟨u, hu, hu_val⟩ := mem_innerOrbitSubgroupSq_iff.mp hmemSq
  have hprod : orbitGenMap ψ (x * p) = u * orbitGenMap ψ x := by
    apply Subtype.ext
    change gaqOp ψ 1 (x * p) = (u : G) * gaqOp ψ 1 x
    rw [gaqOp_one_left_mul, hu_val]
  rw [hprod, QuotientGroup.mk_mul]
  have hu_one : (QuotientGroup.mk u :
      innerOrbitSubgroup ψ ⧸ innerOrbitSubgroup (restrictInnerAut ψ)) = 1 :=
    (QuotientGroup.eq_one_iff u).mpr hu
  rw [hu_one, one_mul]

private noncomputable def orbitGenQuot {G : Type*} [Group G] {ψ : MulAut G} (hP1 : HasP1 ψ) :
    G ⧸ innerOrbitSubgroup ψ →
      innerOrbitSubgroup ψ ⧸ innerOrbitSubgroup (restrictInnerAut ψ) :=
  Quotient.lift (fun x ↦ QuotientGroup.mk (orbitGenMap ψ x)) fun x y hxy ↦ by
    have hrel : x⁻¹ * y ∈ innerOrbitSubgroup ψ := QuotientGroup.leftRel_apply.mp hxy
    have hy : y = x * (x⁻¹ * y) := (mul_inv_cancel_left x y).symm
    conv_rhs => rw [hy]
    exact (orbitGenMap_mul_mk_eq hP1 x hrel).symm

private lemma orbitGenQuot_mk {G : Type*} [Group G] {ψ : MulAut G} (hP1 : HasP1 ψ) (x : G) :
    orbitGenQuot hP1 (QuotientGroup.mk x) = QuotientGroup.mk (orbitGenMap ψ x) :=
  rfl

private lemma exists_orbitGenMap_eq_of_mk_eq {G : Type*} [Group G] {ψ : MulAut G}
    (hP1 : HasP1 ψ) (hP2 : HasP2 ψ) (x : G) {y : innerOrbitSubgroup ψ}
    (hy : QuotientGroup.mk y = orbitGenQuot hP1 (QuotientGroup.mk x)) :
    ∃ g : G, (QuotientGroup.mk g : G ⧸ innerOrbitSubgroup ψ) = QuotientGroup.mk x ∧
      orbitGenMap ψ g = y := by
  rw [orbitGenQuot_mk] at hy
  have hq : (QuotientGroup.mk (y * (orbitGenMap ψ x)⁻¹) :
      innerOrbitSubgroup ψ ⧸ innerOrbitSubgroup (restrictInnerAut ψ)) = 1 := by
    rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hy, mul_inv_cancel]
  have hz_in : y * (orbitGenMap ψ x)⁻¹ ∈ innerOrbitSubgroup (restrictInnerAut ψ) :=
    (QuotientGroup.eq_one_iff _).mp hq
  have hzSq : (y * (orbitGenMap ψ x)⁻¹ : innerOrbitSubgroup ψ).1 ∈ innerOrbitSubgroupSq ψ :=
    mem_innerOrbitSubgroupSq_iff.mpr ⟨_, hz_in, rfl⟩
  rw [hasP1_def] at hP1
  have hconj : x⁻¹ * (y * (orbitGenMap ψ x)⁻¹ : innerOrbitSubgroup ψ).1 * x ∈
      innerOrbitSubgroupSq ψ := by
    simpa only [inv_inv] using hP1.conj_mem _ hzSq x⁻¹
  rw [hasP2_def] at hP2
  have hconj_set : x⁻¹ * (y * (orbitGenMap ψ x)⁻¹ : innerOrbitSubgroup ψ).1 * x ∈
      {g : G | ∃ p ∈ innerOrbitSubgroup ψ, g = gaqOp ψ 1 p} := by
    rw [← hP2]
    exact hconj
  obtain ⟨p, hp, hp_eq⟩ := hconj_set
  refine ⟨x * p, ?_, ?_⟩
  · rw [QuotientGroup.eq, mul_inv_rev, inv_mul_cancel_right]
    exact Subgroup.inv_mem _ hp
  · apply Subtype.ext
    change gaqOp ψ 1 (x * p) = y.1
    rw [gaqOp_one_left_mul, ← hp_eq]
    have hxz : x * (x⁻¹ * (y * (orbitGenMap ψ x)⁻¹ : innerOrbitSubgroup ψ).1 * x) * x⁻¹ =
        y.1 * (gaqOp ψ 1 x)⁻¹ := by
      change x * (x⁻¹ * (y.1 * (gaqOp ψ 1 x)⁻¹) * x) * x⁻¹ = y.1 * (gaqOp ψ 1 x)⁻¹
      group
    rw [hxz, inv_mul_cancel_right]

private lemma orbitGenMap_mul_mem_fix {G : Type*} [Group G] (ψ : MulAut G) (x : G)
    {f : G} (hf : f ∈ fixSubgroup ψ) :
    orbitGenMap ψ (x * f) = orbitGenMap ψ x := by
  rw [orbitGenMap_eq_iff, inv_mul_cancel_left]
  exact hf

private lemma card_preimage_orbitGenQuot_eq {G : Type*} [Group G] {ψ : MulAut G}
    (hP1 : HasP1 ψ) (hP2 : HasP2 ψ)
    (c : innerOrbitSubgroup ψ ⧸ innerOrbitSubgroup (restrictInnerAut ψ))
    (hne : (orbitGenQuot hP1 ⁻¹' {c}).Nonempty) :
    Nat.card (orbitGenQuot hP1 ⁻¹' {c}) * Nat.card (innerOrbitSubgroup ψ) =
      Nat.card (innerOrbitSubgroup (restrictInnerAut ψ)) * Nat.card (fixSubgroup ψ) := by
  let S : Set G := {g : G | orbitGenQuot hP1 (QuotientGroup.mk g) = c}
  have hS_pre : S = QuotientGroup.mk ⁻¹' (orbitGenQuot hP1 ⁻¹' {c}) := rfl
  have hcard1 : Nat.card S =
      Nat.card (innerOrbitSubgroup ψ) * Nat.card (orbitGenQuot hP1 ⁻¹' {c}) := by
    rw [hS_pre, ← Nat.card_prod, Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet _ _)]
  obtain ⟨q₀, hq₀⟩ := hne
  induction q₀ using Quotient.inductionOn' with | h x₀ =>
  have hc : orbitGenQuot hP1 (QuotientGroup.mk x₀) = c := hq₀
  let C : Set (innerOrbitSubgroup ψ) := {y : innerOrbitSubgroup ψ | QuotientGroup.mk y = c}
  have hC_card : Nat.card C = Nat.card (innerOrbitSubgroup (restrictInnerAut ψ)) := by
    have hC_pre : C = QuotientGroup.mk ⁻¹' {c} := rfl
    have hsing : Nat.card ({c} : Set (innerOrbitSubgroup ψ ⧸
        innerOrbitSubgroup (restrictInnerAut ψ))) = 1 :=
      Nat.card_unique
    rw [hC_pre, Nat.card_congr (QuotientGroup.preimageMkEquivSubgroupProdSet _ _),
      Nat.card_prod, hsing, mul_one]
  have hmem : ∀ y : C, ∃ g : G, orbitGenMap ψ g = y.1 := fun y ↦ by
    have hy : QuotientGroup.mk y.1 = orbitGenQuot hP1 (QuotientGroup.mk x₀) := y.2.trans hc.symm
    obtain ⟨g, -, hg⟩ := exists_orbitGenMap_eq_of_mk_eq hP1 hP2 x₀ hy
    exact ⟨g, hg⟩
  let g₀ : C → G := fun y ↦ (hmem y).choose
  have hg₀ : ∀ y : C, orbitGenMap ψ (g₀ y) = y.1 := fun y ↦ (hmem y).choose_spec
  let e : C × fixSubgroup ψ → S := fun ⟨y, f⟩ ↦
    ⟨g₀ y * f.1, by
      change orbitGenQuot hP1 (QuotientGroup.mk (g₀ y * f.1)) = c
      rw [orbitGenQuot_mk, orbitGenMap_mul_mem_fix ψ (g₀ y) f.2, hg₀ y]
      exact y.2⟩
  have he_bij : Function.Bijective e := by
    refine ⟨?_, ?_⟩
    · rintro ⟨y₁, f₁⟩ ⟨y₂, f₂⟩ h12
      have hmul : g₀ y₁ * f₁.1 = g₀ y₂ * f₂.1 := congrArg Subtype.val h12
      have hy12 : y₁ = y₂ := Subtype.ext <| by
        have hmap := congrArg (orbitGenMap ψ) hmul
        rw [orbitGenMap_mul_mem_fix ψ (g₀ y₁) f₁.2,
          orbitGenMap_mul_mem_fix ψ (g₀ y₂) f₂.2, hg₀ y₁, hg₀ y₂] at hmap
        exact hmap
      subst hy12
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel hmul))
    · rintro ⟨g, hg⟩
      have hyC : orbitGenMap ψ g ∈ C := by
        change QuotientGroup.mk (orbitGenMap ψ g) = c
        rw [← orbitGenQuot_mk hP1 g]
        exact hg
      let y : C := ⟨orbitGenMap ψ g, hyC⟩
      have hf : (g₀ y)⁻¹ * g ∈ fixSubgroup ψ :=
        (orbitGenMap_eq_iff ψ g (g₀ y)).mp ((hg₀ y).symm)
      refine ⟨(y, ⟨(g₀ y)⁻¹ * g, hf⟩), Subtype.ext ?_⟩
      exact mul_inv_cancel_left (g₀ y) g
  have hcard2 : Nat.card S =
      Nat.card (innerOrbitSubgroup (restrictInnerAut ψ)) * Nat.card (fixSubgroup ψ) := by
    rw [Nat.card_congr (Equiv.ofBijective e he_bij).symm, Nat.card_prod, hC_card]
  rw [mul_comm, ← hcard1, hcard2]

private noncomputable def equivOfFiniteCardEq {α β : Type*} [Finite α] [Finite β]
    (h : Nat.card α = Nat.card β) : α ≃ β :=
  if h0 : Nat.card α = 0 then
    let hEmptyA : IsEmpty α :=
      (Nat.card_eq_zero.mp h0).resolve_right (not_infinite_iff_finite.mpr inferInstance)
    let hEmptyB : IsEmpty β :=
      (Nat.card_eq_zero.mp (h.symm.trans h0)).resolve_right
        (not_infinite_iff_finite.mpr inferInstance)
    @Equiv.equivOfIsEmpty α β hEmptyA hEmptyB
  else
    have hpos : Nat.card β ≠ 0 := h ▸ h0
    (Nat.equivFinOfCardPos h0).trans
      ((Fin.castOrderIso h).toEquiv.trans (Nat.equivFinOfCardPos hpos).symm)

private lemma exists_quotientEquiv_of_hasP1_hasP2 {G G' : Type*} [Group G] [Group G']
    [Finite G] [Finite G'] {ψ : MulAut G} {ψ' : MulAut G'}
    (hP1 : HasP1 ψ) (hP1' : HasP1 ψ') (hP2 : HasP2 ψ) (hP2' : HasP2 ψ')
    (hcardG : Nat.card G = Nat.card G')
    (hcardFix : Nat.card (fixSubgroup ψ) = Nat.card (fixSubgroup ψ'))
    (h : innerOrbitSubgroup ψ ≃* innerOrbitSubgroup ψ')
    (hcomm : ∀ p, h (restrictInnerAut ψ p) = restrictInnerAut ψ' (h p))
    (hsurj : ∀ a : G, ∃ a' : G',
      (h ⟨gaqOp ψ 1 a, gaqOp_one_left_mem_innerOrbitSubgroup ψ a⟩ : G') = gaqOp ψ' 1 a') :
    ∃ β : G ⧸ innerOrbitSubgroup ψ ≃ G' ⧸ innerOrbitSubgroup ψ',
      ∀ q : G ⧸ innerOrbitSubgroup ψ,
        orbitGenQuot hP1' (β q) =
          QuotientGroup.congr (innerOrbitSubgroup (restrictInnerAut ψ))
            (innerOrbitSubgroup (restrictInnerAut ψ')) h
            (innerOrbitSubgroupSq_map_eq h hcomm) (orbitGenQuot hP1 q) := by
  have hcardRange : Nat.card (Set.range (orbitGenMap ψ)) =
      Nat.card (Set.range (orbitGenMap ψ')) := by
    have h1 := card_eq_card_range_orbitGenMap_mul_card_fixSubgroup ψ
    have h2 := card_eq_card_range_orbitGenMap_mul_card_fixSubgroup ψ'
    have hpos : 0 < Nat.card (fixSubgroup ψ) := Nat.card_pos
    exact Nat.mul_right_cancel hpos (by rw [← h1, hcardG, h2, hcardFix])
  have himg_sub : h '' Set.range (orbitGenMap ψ) ⊆ Set.range (orbitGenMap ψ') := by
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    obtain ⟨a', ha'⟩ := hsurj a
    exact ⟨a', Subtype.ext ha'.symm⟩
  have himg_eq : h '' Set.range (orbitGenMap ψ) = Set.range (orbitGenMap ψ') := by
    have hcard_img : Nat.card (h '' Set.range (orbitGenMap ψ)) =
        Nat.card (Set.range (orbitGenMap ψ')) := by
      rw [Nat.card_image_of_injective h.injective, hcardRange]
    have hbij : Function.Bijective (Set.inclusion himg_sub) :=
      (Nat.bijective_iff_injective_and_card _).mpr ⟨Set.inclusion_injective himg_sub, hcard_img⟩
    refine Set.Subset.antisymm himg_sub fun z hz ↦ ?_
    obtain ⟨⟨w, hw⟩, hwz⟩ := hbij.2 ⟨z, hz⟩
    have hweq : w = z := congrArg Subtype.val hwz
    rwa [← hweq]
  have hmapSq : Subgroup.map h.toMonoidHom (innerOrbitSubgroup (restrictInnerAut ψ)) =
      innerOrbitSubgroup (restrictInnerAut ψ') :=
    innerOrbitSubgroupSq_map_eq h hcomm
  let hBar : innerOrbitSubgroup ψ ⧸ innerOrbitSubgroup (restrictInnerAut ψ) ≃*
      innerOrbitSubgroup ψ' ⧸ innerOrbitSubgroup (restrictInnerAut ψ') :=
    QuotientGroup.congr (innerOrbitSubgroup (restrictInnerAut ψ))
      (innerOrbitSubgroup (restrictInnerAut ψ')) h hmapSq
  have hcardP : Nat.card (innerOrbitSubgroup ψ) = Nat.card (innerOrbitSubgroup ψ') :=
    Nat.card_congr h.toEquiv
  have hcardP2 : Nat.card (innerOrbitSubgroup (restrictInnerAut ψ)) =
      Nat.card (innerOrbitSubgroup (restrictInnerAut ψ')) :=
    Nat.card_congr
      (((Subgroup.equivMapOfInjective (innerOrbitSubgroup (restrictInnerAut ψ))
        h.toMonoidHom h.injective).trans (MulEquiv.subgroupCongr hmapSq)).toEquiv)
  have hfiber_ne : ∀ c, (orbitGenQuot hP1 ⁻¹' {c}).Nonempty ↔
      (orbitGenQuot hP1' ⁻¹' {hBar c}).Nonempty := fun c ↦ by
    constructor
    · rintro ⟨q, hq⟩
      induction q using Quotient.inductionOn' with | h x =>
      obtain ⟨x', hx'⟩ := hsurj x
      refine ⟨QuotientGroup.mk x', ?_⟩
      change orbitGenQuot hP1' (QuotientGroup.mk x') = hBar c
      rw [orbitGenQuot_mk]
      have hx'_eq : orbitGenMap ψ' x' = h (orbitGenMap ψ x) := Subtype.ext hx'.symm
      rw [hx'_eq]
      have hq' : QuotientGroup.mk (orbitGenMap ψ x) = c := hq
      rw [← hq']
      exact (QuotientGroup.congr_mk _ _ h hmapSq (orbitGenMap ψ x)).symm
    · rintro ⟨q', hq'⟩
      induction q' using Quotient.inductionOn' with | h x' =>
      have hx'mem : orbitGenMap ψ' x' ∈ Set.range (orbitGenMap ψ') := ⟨x', rfl⟩
      rw [← himg_eq] at hx'mem
      obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hx'mem
      refine ⟨QuotientGroup.mk x, ?_⟩
      change QuotientGroup.mk (orbitGenMap ψ x) = c
      apply hBar.injective
      rw [QuotientGroup.congr_mk _ _ h hmapSq, hx]
      exact hq'
  have hfiber_card : ∀ c,
      Nat.card (orbitGenQuot hP1 ⁻¹' {c}) =
        Nat.card (orbitGenQuot hP1' ⁻¹' {hBar c}) := fun c ↦ by
    classical
    by_cases hne : (orbitGenQuot hP1 ⁻¹' {c}).Nonempty
    · have hne' := (hfiber_ne c).mp hne
      have h1 := card_preimage_orbitGenQuot_eq hP1 hP2 c hne
      have h2 := card_preimage_orbitGenQuot_eq hP1' hP2' (hBar c) hne'
      have hposP : 0 < Nat.card (innerOrbitSubgroup ψ) := Nat.card_pos
      exact Nat.mul_right_cancel hposP (by rw [h1, hcardP2, hcardFix, ← h2, hcardP])
    · have hne' : ¬ (orbitGenQuot hP1' ⁻¹' {hBar c}).Nonempty := by
        intro hcon
        exact hne ((hfiber_ne c).mpr hcon)
      rw [Set.not_nonempty_iff_eq_empty] at hne hne'
      rw [hne, hne']
      simp only [Nat.card_of_isEmpty]
  let eFiber : ∀ c,
      (orbitGenQuot hP1 ⁻¹' {c} : Set (G ⧸ innerOrbitSubgroup ψ)) ≃
        (orbitGenQuot hP1' ⁻¹' {hBar c} : Set (G' ⧸ innerOrbitSubgroup ψ')) :=
    fun c ↦ equivOfFiniteCardEq (hfiber_card c)
  have hleft : ∀ {c₁ c₂ : innerOrbitSubgroup ψ ⧸ innerOrbitSubgroup (restrictInnerAut ψ)}
      (hc : c₁ = c₂)
      (x₁ : (orbitGenQuot hP1' ⁻¹' {hBar c₁} : Set (G' ⧸ innerOrbitSubgroup ψ')))
      (x₂ : (orbitGenQuot hP1' ⁻¹' {hBar c₂} : Set (G' ⧸ innerOrbitSubgroup ψ'))),
      x₁.1 = x₂.1 → ((eFiber c₁).symm x₁).1 = ((eFiber c₂).symm x₂).1 := by
    rintro c₁ _ rfl x₁ x₂ hx
    congr 2
    exact Subtype.ext hx
  have hright : ∀ {c₁ c₂ : innerOrbitSubgroup ψ ⧸ innerOrbitSubgroup (restrictInnerAut ψ)}
      (hc : c₁ = c₂)
      (x₁ : (orbitGenQuot hP1 ⁻¹' {c₁} : Set (G ⧸ innerOrbitSubgroup ψ)))
      (x₂ : (orbitGenQuot hP1 ⁻¹' {c₂} : Set (G ⧸ innerOrbitSubgroup ψ))),
      x₁.1 = x₂.1 → (eFiber c₁ x₁).1 = (eFiber c₂ x₂).1 := by
    rintro c₁ _ rfl x₁ x₂ hx
    congr 2
    exact Subtype.ext hx
  refine ⟨
    { toFun := fun q ↦ (eFiber (orbitGenQuot hP1 q) ⟨q, rfl⟩).1
      invFun := fun q' ↦ ((eFiber (hBar.symm (orbitGenQuot hP1' q'))).symm
        ⟨q', by simp only [Set.mem_preimage, Set.mem_singleton_iff,
          MulEquiv.apply_symm_apply]⟩).1
      left_inv := fun q ↦ by
        let c := orbitGenQuot hP1 q
        let u := eFiber c ⟨q, rfl⟩
        have hc : hBar.symm (orbitGenQuot hP1' u.1) = c := by
          have hu : orbitGenQuot hP1' u.1 = hBar c := u.2
          rw [hu, MulEquiv.symm_apply_apply]
        exact (hleft hc ⟨u.1, by simp only [Set.mem_preimage, Set.mem_singleton_iff,
          MulEquiv.apply_symm_apply]⟩ u rfl).trans
          (congrArg Subtype.val ((eFiber c).symm_apply_apply ⟨q, rfl⟩))
      right_inv := fun q' ↦ by
        let c' := hBar.symm (orbitGenQuot hP1' q')
        let v := (eFiber c').symm ⟨q', by
          simp only [Set.mem_preimage, Set.mem_singleton_iff, c', MulEquiv.apply_symm_apply]⟩
        have hv : orbitGenQuot hP1 v.1 = c' := v.2
        exact (hright hv ⟨v.1, rfl⟩ v rfl).trans
          (congrArg Subtype.val ((eFiber c').apply_symm_apply _)) },
    fun q ↦ (eFiber (orbitGenQuot hP1 q) ⟨q, rfl⟩).2⟩

/-- Classification criterion for finite generalized Alexander quandles
`JoyceCoset (⊥ : Subgroup G) ψ` and `JoyceCoset (⊥ : Subgroup G') ψ'` satisfying properties
`(P1)` and `(P2)`. -/
theorem joyceCosetBot_equiv_iff_of_hasP1_hasP2 {G G' : Type*} [Group G] [Group G']
    [Finite G] [Finite G'] {ψ : MulAut G} {ψ' : MulAut G'}
    (hP1 : HasP1 ψ) (hP1' : HasP1 ψ') (hP2 : HasP2 ψ) (hP2' : HasP2 ψ') :
    Nonempty (JoyceCoset (⊥ : Subgroup G) ψ ≃◃ JoyceCoset (⊥ : Subgroup G') ψ') ↔
      Nat.card G = Nat.card G' ∧
      Nat.card (fixSubgroup ψ) = Nat.card (fixSubgroup ψ') ∧
      ∃ h : innerOrbitSubgroup ψ ≃* innerOrbitSubgroup ψ',
        (∀ p, h (restrictInnerAut ψ p) = restrictInnerAut ψ' (h p)) ∧
        ∀ a : G, ∃ a' : G',
          (h ⟨gaqOp ψ 1 a, gaqOp_one_left_mem_innerOrbitSubgroup ψ a⟩ : G') =
            gaqOp ψ' 1 a' := by
  constructor
  · intro hne
    obtain ⟨f, hf⟩ := joyceCosetBot_exists_equiv_one hne
    have hcardG : Nat.card G = Nat.card G' := Nat.card_congr (equivUnderlying f)
    let eFix : fixSubgroup ψ ≃ fixSubgroup ψ' :=
      { toFun := fun g ↦ ⟨equivUnderlying f g.1,
          (equivUnderlying_mem_fixSubgroup_iff f hf g.1).mp g.2⟩
        invFun := fun g' ↦ ⟨(equivUnderlying f).symm g'.1, by
          rw [equivUnderlying_mem_fixSubgroup_iff f hf, (equivUnderlying f).apply_symm_apply]
          exact g'.2⟩
        left_inv := fun g ↦ Subtype.ext ((equivUnderlying f).symm_apply_apply g.1)
        right_inv := fun g' ↦ Subtype.ext ((equivUnderlying f).apply_symm_apply g'.1) }
    refine ⟨hcardG, Nat.card_congr eFix, restrictInnerOrbitMulEquiv f hf,
      restrictInnerOrbitMulEquiv_comm_aut f hf, fun a ↦ ⟨equivUnderlying f a, ?_⟩⟩
    rw [coe_restrictInnerOrbitMulEquiv_apply, equivUnderlying_gaqOp, equivUnderlying_one f hf]
  · rintro ⟨hcardG, hcardFix, h, hcomm, hsurj⟩
    have hmapSq : Subgroup.map h.toMonoidHom (innerOrbitSubgroup (restrictInnerAut ψ)) =
        innerOrbitSubgroup (restrictInnerAut ψ') :=
      innerOrbitSubgroupSq_map_eq h hcomm
    obtain ⟨β, hβ_comm⟩ :=
      exists_quotientEquiv_of_hasP1_hasP2 hP1 hP1' hP2 hP2' hcardG hcardFix h hcomm hsurj
    obtain ⟨A, hA, -⟩ := (innerOrbitSubgroup ψ).exists_isComplement_left 1
    have hb_exists : ∀ a : A, ∃ b' : G',
        (QuotientGroup.mk b' : G' ⧸ innerOrbitSubgroup ψ') = β (QuotientGroup.mk a.1) ∧
          orbitGenMap ψ' b' = h (orbitGenMap ψ a.1) := fun a ↦ by
      obtain ⟨x', hx'⟩ := QuotientGroup.mk_surjective (β (QuotientGroup.mk a.1))
      have hmk_eq : (QuotientGroup.mk (h (orbitGenMap ψ a.1)) :
            innerOrbitSubgroup ψ' ⧸ innerOrbitSubgroup (restrictInnerAut ψ')) =
          orbitGenQuot hP1' (QuotientGroup.mk x') := by
        rw [hx', hβ_comm, orbitGenQuot_mk]
        exact (QuotientGroup.congr_mk _ _ h hmapSq (orbitGenMap ψ a.1)).symm
      obtain ⟨b', hb'1, hb'2⟩ := exists_orbitGenMap_eq_of_mk_eq hP1' hP2' x' hmk_eq
      exact ⟨b', hb'1.trans hx', hb'2⟩
    let b' : A → G' := fun a ↦ (hb_exists a).choose
    have hb'1 : ∀ a : A,
        (QuotientGroup.mk (b' a) : G' ⧸ innerOrbitSubgroup ψ') = β (QuotientGroup.mk a.1) :=
      fun a ↦ (hb_exists a).choose_spec.1
    have hb'2 : ∀ a : A, orbitGenMap ψ' (b' a) = h (orbitGenMap ψ a.1) :=
      fun a ↦ (hb_exists a).choose_spec.2
    let A' : Set G' := Set.range b'
    have hA_bij := Subgroup.isComplement_subgroup_right_iff_bijective.mp hA
    have hb'_inj : Function.Injective b' := fun a₁ a₂ ha ↦ by
      apply hA_bij.injective
      apply β.injective
      change β (QuotientGroup.mk a₁.1) = β (QuotientGroup.mk a₂.1)
      rw [← hb'1 a₁, ← hb'1 a₂, ha]
    have hA' : Subgroup.IsComplement A' (innerOrbitSubgroup ψ') := by
      rw [Subgroup.isComplement_subgroup_right_iff_bijective]
      refine ⟨?_, ?_⟩
      · rintro ⟨_, a₁, rfl⟩ ⟨_, a₂, rfl⟩ ha
        have ha_eq : a₁ = a₂ := hA_bij.injective <| β.injective <| by
          change β (QuotientGroup.mk a₁.1) = β (QuotientGroup.mk a₂.1)
          rw [← hb'1 a₁, ← hb'1 a₂]
          exact ha
        exact Subtype.ext (congrArg b' ha_eq)
      · intro q'
        obtain ⟨a, ha⟩ := hA_bij.surjective (β.symm q')
        refine ⟨⟨b' a, ⟨a, rfl⟩⟩, ?_⟩
        change (QuotientGroup.mk (b' a) : G' ⧸ innerOrbitSubgroup ψ') = q'
        rw [hb'1 a]
        have ha' : (QuotientGroup.mk a.1 : G ⧸ innerOrbitSubgroup ψ) = β.symm q' := ha
        rw [ha', β.apply_symm_apply]
    let k : A ≃ A' := Equiv.ofBijective (fun a ↦ ⟨b' a, ⟨a, rfl⟩⟩)
      ⟨fun a₁ a₂ ha ↦ hb'_inj (congrArg Subtype.val ha),
       fun ⟨_, a, rfl⟩ ↦ ⟨a, rfl⟩⟩
    refine (joyceCosetBot_equiv_iff ψ ψ').mpr ⟨h, hcomm, A, A', hA, hA', k, fun a ↦ ?_⟩
    exact (congrArg Subtype.val (hb'2 a)).symm

/-- Classification criterion for finite generalized Alexander quandles `GenAlexander G ψ` and
`GenAlexander G' ψ'` satisfying properties `(P1)` and `(P2)`. -/
theorem genAlexander_equiv_iff_of_hasP1_hasP2 {G G' : Type*} [Group G] [Group G']
    [Finite G] [Finite G'] {ψ : MulAut G} {ψ' : MulAut G'}
    (hP1 : HasP1 ψ) (hP1' : HasP1 ψ') (hP2 : HasP2 ψ) (hP2' : HasP2 ψ') :
    Nonempty (GenAlexander G ψ ≃◃ GenAlexander G' ψ') ↔
      Nat.card G = Nat.card G' ∧
      Nat.card (fixSubgroup ψ) = Nat.card (fixSubgroup ψ') ∧
      ∃ h : innerOrbitSubgroup ψ ≃* innerOrbitSubgroup ψ',
        (∀ p, h (restrictInnerAut ψ p) = restrictInnerAut ψ' (h p)) ∧
        ∀ a : G, ∃ a' : G',
          (h ⟨gaqOp ψ 1 a, gaqOp_one_left_mem_innerOrbitSubgroup ψ a⟩ : G') =
            gaqOp ψ' 1 a' :=
  (genAlexander_equiv_iff_joyceCosetBot ψ ψ').trans
    (joyceCosetBot_equiv_iff_of_hasP1_hasP2 hP1 hP1' hP2 hP2')

end FiniteHasP1HasP2

end Papers.arxiv_2406_01074

end
