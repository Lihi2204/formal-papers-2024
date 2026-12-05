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


public import Papers.arxiv_2405_04141.IteratedCentralProducts

/-!
# Factor-Exchange Isomorphisms for Extraspecial and Almost Extraspecial 2-Groups

Formalizes the 2-group central-product factor-exchange isomorphisms $D_8 \\circ C_4 \\simeq_*
    Q_8 \\circ C_4$,
$D_8^{\\circ n} \\circ C_4 \\simeq_* (D_8^{\\circ (n-1)} \\circ Q_8) \\circ C_4$,
    and $Q_8 \\circ Q_8 \\simeq_* D_8 \\circ D_8$
(`main.tex` Section 2, lines 124–126).
-/

public section

namespace Papers.arxiv_2405_04141

open Subgroup
open scoped commutatorElement

/-! ### 4. Factor-Exchange Identities (`main.tex` lines 124–127) -/

section FactorExchangeIdentities

/-- Universal homomorphism out of `DihedralGroup 4` via `ModularMaximalCyclicGroup 2 0 ≃* D_8`. -/
def dihedralFourLiftHom {G : Type*} [Group G] (r s : G)
    (hr : r ^ 4 = 1) (hs : s ^ 2 = 1) (hsr : s * r = r⁻¹ * s) : DihedralGroup 4 →* G :=
  (ModularMaximalCyclicGroup.liftHomZero 2 r s (by simpa using hr) hs (by
    rw [hsr]; congr 1
    calc r⁻¹ = r⁻¹ * r ^ 4 := by rw [hr, mul_one]
      _ = r ^ (2 + 1) := by group)).comp
    ModularMaximalCyclicGroup.mulEquivDihedralFour.symm.toMonoidHom

lemma dihedralFourLiftHom_r {G : Type*} [Group G] (r s : G)
    (hr : r ^ 4 = 1) (hs : s ^ 2 = 1) (hsr : s * r = r⁻¹ * s) (i : ZMod 4) :
    dihedralFourLiftHom r s hr hs hsr (.r i) = r ^ i.val := by
  simp [dihedralFourLiftHom, ModularMaximalCyclicGroup.mulEquivDihedralFour_symm_r,
    ModularMaximalCyclicGroup.liftHomZero_apply]

lemma dihedralFourLiftHom_sr {G : Type*} [Group G] (r s : G)
    (hr : r ^ 4 = 1) (hs : s ^ 2 = 1) (hsr : s * r = r⁻¹ * s) (i : ZMod 4) :
    dihedralFourLiftHom r s hr hs hsr (.sr i) = r ^ (-i).val * s := by
  simp [dihedralFourLiftHom, ModularMaximalCyclicGroup.mulEquivDihedralFour_symm_sr,
    ModularMaximalCyclicGroup.liftHomZero_apply, ZMod.val_one]

lemma mem_center_dihedralFour_iff (g : DihedralGroup 4) :
    g ∈ Subgroup.center (DihedralGroup 4) ↔ g = .r 0 ∨ g = .r 2 := by
  rw [Subgroup.mem_center_iff]; rcases g with i | i <;> fin_cases i <;> decide

lemma mem_center_quaternionTwo_iff (g : QuaternionGroup 2) :
    g ∈ Subgroup.center (QuaternionGroup 2) ↔ g = .a 0 ∨ g = .a 2 := by
  rw [Subgroup.mem_center_iff]; rcases g with i | i <;> fin_cases i <;> decide

lemma apply_eq_of_natCard_eq_two {H₁ H₂ : Type*} [Group H₁] [Group H₂]
    (h₂ : Nat.card H₂ = 2) (θ : H₁ ≃* H₂) {x : H₁} (hx : x ≠ 1) {y : H₂} (hy1 : y ≠ 1) : θ x =
        y := by
  have : Finite H₂ := Nat.finite_of_card_ne_zero (by omega)
  let _ : Fintype H₂ := Fintype.ofFinite H₂
  have hθx : θ x ≠ 1 := (map_ne_one_iff θ θ.injective).mpr hx
  by_contra hne
  have hinj : Function.Injective ![1, y, θ x] := by
    intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Ne.symm]
  have hle := Fintype.card_le_of_injective _ hinj
  rw [Fintype.card_fin, ← Nat.card_eq_fintype_card, h₂] at hle; omega

private lemma mul_sq_of_commute {G : Type*} [Group G] {a b : G} (h : Commute a b) :
    (a * b) ^ 2 = a ^ 2 * b ^ 2 :=
  calc (a * b) ^ 2 = (a * b) * (a * b) := sq _
    _ = a * (b * a * b) := by simp only [mul_assoc]
    _ = a * (a * b * b) := by rw [h.eq]
    _ = a ^ 2 * b ^ 2 := by simp only [mul_assoc, sq]

/-- Homomorphism from $Q_8$ into $G$ built from two commuting copies of $D_8$ agreeing on the
central involution. -/
noncomputable def q8ToD8CentralFactor {G : Type*} [Group G]
    (e₁ e₂ : DihedralGroup 4 →* G) (hcomm : ∀ x y, Commute (e₁ x) (e₂ y))
    (hcenter : e₁ (.r 2) = e₂ (.r 2)) : QuaternionGroup 2 →* G :=
  QuaternionGroup.liftHom (c := e₁ (.r 1)) (x := e₁ (.sr 0) * e₂ (.r 3))
    (by rw [← map_pow]; exact (congrArg e₁
      (show (DihedralGroup.r (1 : ZMod 4)) ^ 4 = 1 by decide)).trans (map_one e₁))
    (show (e₁ (.sr 0) * e₂ (.r 3)) ^ 2 = (e₁ (.r 1)) ^ (2 : ℕ) by
      calc (e₁ (.sr 0) * e₂ (.r 3)) ^ 2 = e₁ ((.sr 0) ^ 2) * e₂ ((.r 3) ^ 2) := by
              rw [mul_sq_of_commute (hcomm _ _), ← map_pow, ← map_pow]
        _ = 1 * e₂ (.r 2) := by
              rw [show (DihedralGroup.sr (0 : ZMod 4)) ^ 2 = 1 by decide, map_one,
                show (DihedralGroup.r (3 : ZMod 4)) ^ 2 = .r 2 by decide]
        _ = e₁ (.r 2) := by rw [one_mul, ← hcenter]
        _ = (e₁ (.r 1)) ^ (2 : ℕ) := by
              rw [← map_pow]; exact congrArg e₁
                (show (DihedralGroup.r (2 : ZMod 4)) =
                    (DihedralGroup.r (1 : ZMod 4)) ^ 2 by decide))
    (by
      calc (e₁ (.sr 0) * e₂ (.r 3)) * e₁ (.r 1) * (e₁ (.sr 0) * e₂ (.r 3))⁻¹
          = e₁ (.sr 0 * (.r 1 * (.sr 0)⁻¹)) := by
              rw [mul_inv_rev]; simp only [mul_assoc]
              rw [← mul_assoc (e₂ (.r 3)), ← (hcomm _ _).eq, mul_assoc (e₁ (.r 1)),
                ← mul_assoc (e₂ (.r 3)), mul_inv_cancel, one_mul, ← map_inv, ← map_mul, ← map_mul]
        _ = (e₁ (.r 1))⁻¹ := by
              rw [← map_inv]; exact congrArg e₁
                (show (DihedralGroup.sr (0 : ZMod 4)) * (.r 1 * (.sr 0)⁻¹) = (.r 1)⁻¹ by decide))

/-- Homomorphism from $D_8$ into $G$ built from two commuting copies of $Q_8$ agreeing on the
central involution. -/
noncomputable def d8ToQ8CentralFactor {G : Type*} [Group G]
    (e₁ e₂ : QuaternionGroup 2 →* G) (hcomm : ∀ x y, Commute (e₁ x) (e₂ y))
    (hcenter : e₁ (.a 2) = e₂ (.a 2)) : DihedralGroup 4 →* G :=
  dihedralFourLiftHom (e₁ (.a 1)) (e₁ (.xa 0) * e₂ (.a 1))
    (by rw [← map_pow]; exact (congrArg e₁
      (show (QuaternionGroup.a (n := 2) 1) ^ 4 = 1 by decide)).trans (map_one e₁))
    (by
      calc (e₁ (.xa 0) * e₂ (.a 1)) ^ 2 = e₁ ((.xa 0) ^ 2) * e₂ ((.a 1) ^ 2) := by
              rw [mul_sq_of_commute (hcomm _ _), ← map_pow, ← map_pow]
        _ = e₁ (.a 2) * e₂ (.a 2) := by
              rw [show (QuaternionGroup.xa (n := 2) 0) ^ 2 = .a 2 by decide,
                show (QuaternionGroup.a (n := 2) 1) ^ 2 = .a 2 by decide]
        _ = e₁ (.a 2 * .a 2) := by rw [← hcenter, ← map_mul]
        _ = 1 := by rw [show (QuaternionGroup.a (n := 2) 2) * .a 2 = 1 by decide, map_one])
    (by
      calc (e₁ (.xa 0) * e₂ (.a 1)) * e₁ (.a 1) = e₁ (.xa 0 * .a 1) * e₂ (.a 1) := by
              rw [mul_assoc, ← (hcomm _ _).eq, ← mul_assoc, ← map_mul]
        _ = e₁ ((.a 1)⁻¹ * .xa 0) * e₂ (.a 1) := by
              rw [show (QuaternionGroup.xa (n := 2) 0) * .a 1 = (.a 1)⁻¹ * .xa 0 by decide]
        _ = (e₁ (.a 1))⁻¹ * (e₁ (.xa 0) * e₂ (.a 1)) := by rw [map_mul, map_inv, mul_assoc])

private lemma zpowers_two_le_center_zmod4 :
    Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ≤
      Subgroup.center (Multiplicative (ZMod 4)) := by
  rw [Subgroup.center_eq_top]; exact le_top

private noncomputable def d8CentralC4_toR :
    Group.CentralProduct (le_refl (Subgroup.center (DihedralGroup 4)))
        zpowers_two_le_center_zmod4
        (centerIsoCyclicPrimeSq isExtraspecialPGroup_two_dihedralGroup_four) →*
      Group.CentralProduct (le_refl (Subgroup.center (QuaternionGroup 2)))
        zpowers_two_le_center_zmod4
        (centerIsoCyclicPrimeSq isExtraspecialPGroup_two_quaternionGroup_two) := by
  let θ_D := centerIsoCyclicPrimeSq isExtraspecialPGroup_two_dihedralGroup_four
  let θ_Q := centerIsoCyclicPrimeSq isExtraspecialPGroup_two_quaternionGroup_two
  let inlQ := Group.CentralProduct.inl
    (le_refl (Subgroup.center (QuaternionGroup 2))) zpowers_two_le_center_zmod4 θ_Q
  let inrQ := Group.CentralProduct.inr
    (le_refl (Subgroup.center (QuaternionGroup 2))) zpowers_two_le_center_zmod4 θ_Q
  have hr2_mem : (DihedralGroup.r (2 : ZMod 4)) ∈ Subgroup.center (DihedralGroup 4) :=
    (mem_center_dihedralFour_iff _).mpr (Or.inr rfl)
  have ha2_mem : (QuaternionGroup.a (n := 2) 2) ∈ Subgroup.center (QuaternionGroup 2) :=
    (mem_center_quaternionTwo_iff _).mpr (Or.inr rfl)
  have hθD_r2 : (θ_D ⟨.r 2, hr2_mem⟩ : Multiplicative (ZMod 4)) = Multiplicative.ofAdd 2 :=
    congrArg Subtype.val (apply_eq_of_natCard_eq_two (natCard_zpowers_primeSq 2) θ_D
      (fun h ↦ (by decide : (DihedralGroup.r (2 : ZMod 4)) ≠ 1) (congrArg Subtype.val h))
      (y := ⟨Multiplicative.ofAdd 2, Subgroup.mem_zpowers _⟩)
      (fun h ↦ (by decide : Multiplicative.ofAdd (2 : ZMod 4) ≠ 1) (congrArg Subtype.val h)))
  have hθQ_a2 : (θ_Q ⟨.a 2, ha2_mem⟩ : Multiplicative (ZMod 4)) = Multiplicative.ofAdd 2 :=
    congrArg Subtype.val (apply_eq_of_natCard_eq_two (natCard_zpowers_primeSq 2) θ_Q
      (fun h ↦ (show (QuaternionGroup.a (n := 2) 2) ≠ (1 : QuaternionGroup 2) by decide)
        (congrArg Subtype.val h))
      (y := ⟨Multiplicative.ofAdd 2, Subgroup.mem_zpowers _⟩)
      (fun h ↦ (show Multiplicative.ofAdd (2 : ZMod 4) ≠ (1 : Multiplicative (ZMod 4)) by decide)
        (congrArg Subtype.val h)))
  have ha2_eq_c2 : inlQ (.a 2) = inrQ (Multiplicative.ofAdd 2) :=
    (Group.CentralProduct.inl_coe_eq_inr_theta _ zpowers_two_le_center_zmod4 θ_Q
      ⟨.a 2, ha2_mem⟩).trans (congrArg _ hθQ_a2)
  have hcommQ := Group.CentralProduct.commute_inl_inr
    (le_refl (Subgroup.center (QuaternionGroup 2))) zpowers_two_le_center_zmod4 θ_Q
  let φD := dihedralFourLiftHom (inlQ (.a 1)) (inlQ (.xa 0) * inrQ (Multiplicative.ofAdd 1))
    (by rw [← map_pow]; exact (congrArg inlQ
      (show (QuaternionGroup.a (n := 2) 1) ^ 4 = 1 by decide)).trans (map_one inlQ))
    (by
      calc (inlQ (.xa 0) * inrQ (Multiplicative.ofAdd 1)) ^ 2
          = inlQ ((.xa 0) ^ 2) * inrQ ((Multiplicative.ofAdd 1) ^ 2) := by
              rw [mul_sq_of_commute (hcommQ _ _), ← map_pow, ← map_pow]
        _ = inrQ (Multiplicative.ofAdd 2) * inrQ (Multiplicative.ofAdd 2) := by
              rw [show (QuaternionGroup.xa (n := 2) 0) ^ 2 = .a 2 by decide, ha2_eq_c2,
                show (Multiplicative.ofAdd (1 : ZMod 4)) ^ 2 = Multiplicative.ofAdd 2 by decide]
        _ = 1 := by
              rw [← map_mul,
                show Multiplicative.ofAdd (2 : ZMod 4) * Multiplicative.ofAdd 2 = 1 by decide,
                map_one])
    (by
      calc (inlQ (.xa 0) * inrQ (Multiplicative.ofAdd 1)) * inlQ (.a 1)
          = inlQ (.xa 0 * .a 1) * inrQ (Multiplicative.ofAdd 1) := by
              rw [mul_assoc, ← (hcommQ _ _).eq, ← mul_assoc, ← map_mul]
        _ = inlQ ((.a 1)⁻¹ * .xa 0) * inrQ (Multiplicative.ofAdd 1) := by
              rw [show (QuaternionGroup.xa (n := 2) 0) * .a 1 = (.a 1)⁻¹ * .xa 0 by decide]
        _ = (inlQ (.a 1))⁻¹ * (inlQ (.xa 0) * inrQ (Multiplicative.ofAdd 1)) := by
              rw [map_mul, map_inv, mul_assoc])
  exact centralProductLiftHom (le_refl (Subgroup.center (DihedralGroup 4)))
    zpowers_two_le_center_zmod4 θ_D φD inrQ
    (fun a b ↦ show Commute _ _ from Subgroup.mem_center_iff.mp
      (inr_mem_center_of_mem_center _ zpowers_two_le_center_zmod4 θ_Q
        (Subgroup.mem_center_iff.mpr fun _ ↦ mul_comm _ _)) (φD a))
    (fun z ↦ by
      rcases (mem_center_dihedralFour_iff z.1).mp z.2 with h0 | h2
      · have hz0 : z = 1 := Subtype.ext h0; rw [hz0]; simp only [OneMemClass.coe_one, map_one]
      · have hz2 : z = ⟨.r 2, hr2_mem⟩ := Subtype.ext h2
        rw [hz2, hθD_r2]; dsimp only [φD]; rw [dihedralFourLiftHom_r, ← map_pow]
        exact (congrArg inlQ (by decide : (QuaternionGroup.a (n := 2) 1) ^ (2 : ZMod 4).val =
          .a 2)).trans ha2_eq_c2)

private noncomputable def d8CentralC4_toL :
    Group.CentralProduct (le_refl (Subgroup.center (QuaternionGroup 2)))
        zpowers_two_le_center_zmod4
        (centerIsoCyclicPrimeSq isExtraspecialPGroup_two_quaternionGroup_two) →*
      Group.CentralProduct (le_refl (Subgroup.center (DihedralGroup 4)))
        zpowers_two_le_center_zmod4
        (centerIsoCyclicPrimeSq isExtraspecialPGroup_two_dihedralGroup_four) := by
  let θ_D := centerIsoCyclicPrimeSq isExtraspecialPGroup_two_dihedralGroup_four
  let θ_Q := centerIsoCyclicPrimeSq isExtraspecialPGroup_two_quaternionGroup_two
  let inlD := Group.CentralProduct.inl
    (le_refl (Subgroup.center (DihedralGroup 4))) zpowers_two_le_center_zmod4 θ_D
  let inrD := Group.CentralProduct.inr
    (le_refl (Subgroup.center (DihedralGroup 4))) zpowers_two_le_center_zmod4 θ_D
  have hr2_mem : (DihedralGroup.r (2 : ZMod 4)) ∈ Subgroup.center (DihedralGroup 4) :=
    (mem_center_dihedralFour_iff _).mpr (Or.inr rfl)
  have ha2_mem : (QuaternionGroup.a (n := 2) 2) ∈ Subgroup.center (QuaternionGroup 2) :=
    (mem_center_quaternionTwo_iff _).mpr (Or.inr rfl)
  have hθD_r2 : (θ_D ⟨.r 2, hr2_mem⟩ : Multiplicative (ZMod 4)) = Multiplicative.ofAdd 2 :=
    congrArg Subtype.val (apply_eq_of_natCard_eq_two (natCard_zpowers_primeSq 2) θ_D
      (fun h ↦ (by decide : (DihedralGroup.r (2 : ZMod 4)) ≠ 1) (congrArg Subtype.val h))
      (y := ⟨Multiplicative.ofAdd 2, Subgroup.mem_zpowers _⟩)
      (fun h ↦ (by decide : Multiplicative.ofAdd (2 : ZMod 4) ≠ 1) (congrArg Subtype.val h)))
  have hθQ_a2 : (θ_Q ⟨.a 2, ha2_mem⟩ : Multiplicative (ZMod 4)) = Multiplicative.ofAdd 2 :=
    congrArg Subtype.val (apply_eq_of_natCard_eq_two (natCard_zpowers_primeSq 2) θ_Q
      (fun h ↦ (show (QuaternionGroup.a (n := 2) 2) ≠ (1 : QuaternionGroup 2) by decide)
        (congrArg Subtype.val h))
      (y := ⟨Multiplicative.ofAdd 2, Subgroup.mem_zpowers _⟩)
      (fun h ↦ (show Multiplicative.ofAdd (2 : ZMod 4) ≠ (1 : Multiplicative (ZMod 4)) by decide)
        (congrArg Subtype.val h)))
  have hr2_eq_c2 : inlD (.r 2) = inrD (Multiplicative.ofAdd 2) :=
    (Group.CentralProduct.inl_coe_eq_inr_theta _ zpowers_two_le_center_zmod4 θ_D
      ⟨.r 2, hr2_mem⟩).trans (congrArg _ hθD_r2)
  have hcommD := Group.CentralProduct.commute_inl_inr
    (le_refl (Subgroup.center (DihedralGroup 4))) zpowers_two_le_center_zmod4 θ_D
  let φQ := QuaternionGroup.liftHom
    (c := inlD (.r 1)) (x := inlD (.sr 0) * inrD (Multiplicative.ofAdd 3))
    (by rw [← map_pow]; exact (congrArg inlD
      (show (DihedralGroup.r (1 : ZMod 4)) ^ 4 = 1 by decide)).trans (map_one inlD))
    (show (inlD (.sr 0) * inrD (Multiplicative.ofAdd 3)) ^ 2 = (inlD (.r 1)) ^ (2 : ℕ) by
      calc (inlD (.sr 0) * inrD (Multiplicative.ofAdd 3)) ^ 2
          = inlD ((.sr 0) ^ 2) * inrD ((Multiplicative.ofAdd 3) ^ 2) := by
              rw [mul_sq_of_commute (hcommD _ _), ← map_pow, ← map_pow]
        _ = 1 * inrD (Multiplicative.ofAdd 2) := by
              rw [show (DihedralGroup.sr (0 : ZMod 4)) ^ 2 = 1 by decide, map_one,
                show (Multiplicative.ofAdd (3 : ZMod 4)) ^ 2 = Multiplicative.ofAdd 2 by decide]
        _ = (inlD (.r 1)) ^ (2 : ℕ) := by
              rw [one_mul, ← hr2_eq_c2, ← map_pow]; exact congrArg inlD
                (show (DihedralGroup.r (2 : ZMod 4)) =
                    (DihedralGroup.r (1 : ZMod 4)) ^ 2 by decide))
    (by
      calc (inlD (.sr 0) * inrD (Multiplicative.ofAdd 3)) * inlD (.r 1) *
            (inlD (.sr 0) * inrD (Multiplicative.ofAdd 3))⁻¹
          = inlD (.sr 0 * (.r 1 * (.sr 0)⁻¹)) := by
              rw [mul_inv_rev]; simp only [mul_assoc]
              rw [← mul_assoc (inrD _), ← (hcommD _ _).eq, mul_assoc (inlD (.r 1)),
                ← mul_assoc (inrD _), mul_inv_cancel, one_mul, ← map_inv, ← map_mul, ← map_mul]
        _ = (inlD (.r 1))⁻¹ := by
              rw [← map_inv]; exact congrArg inlD
                (show (DihedralGroup.sr (0 : ZMod 4)) * (.r 1 * (.sr 0)⁻¹) = (.r 1)⁻¹ by decide))
  exact centralProductLiftHom (le_refl (Subgroup.center (QuaternionGroup 2)))
    zpowers_two_le_center_zmod4 θ_Q φQ inrD
    (fun a b ↦ show Commute _ _ from Subgroup.mem_center_iff.mp
      (inr_mem_center_of_mem_center _ zpowers_two_le_center_zmod4 θ_D
        (Subgroup.mem_center_iff.mpr fun _ ↦ mul_comm _ _)) (φQ a))
    (fun z ↦ by
      rcases (mem_center_quaternionTwo_iff z.1).mp z.2 with h0 | h2
      · have hz0 : z = 1 := Subtype.ext h0; rw [hz0]; simp only [OneMemClass.coe_one, map_one]
      · have hz2 : z = ⟨.a 2, ha2_mem⟩ := Subtype.ext h2
        have ha2_pow : (QuaternionGroup.a (n := 2) 2) = (QuaternionGroup.a 1) ^ (2 : ℕ) := rfl
        rw [hz2, hθQ_a2]; dsimp only [φQ]; change φQ (.a 2) = _
        rw [ha2_pow, map_pow, QuaternionGroup.liftHom_a_one, ← map_pow]; exact hr2_eq_c2)

private noncomputable def d8CentralC4Aux :
    Group.CentralProduct (le_refl (Subgroup.center (DihedralGroup 4)))
        zpowers_two_le_center_zmod4
        (centerIsoCyclicPrimeSq isExtraspecialPGroup_two_dihedralGroup_four) ≃*
      Group.CentralProduct (le_refl (Subgroup.center (QuaternionGroup 2)))
        zpowers_two_le_center_zmod4
        (centerIsoCyclicPrimeSq isExtraspecialPGroup_two_quaternionGroup_two) := by
  let θ_D := centerIsoCyclicPrimeSq isExtraspecialPGroup_two_dihedralGroup_four
  let θ_Q := centerIsoCyclicPrimeSq isExtraspecialPGroup_two_quaternionGroup_two
  let inlD := Group.CentralProduct.inl
    (le_refl (Subgroup.center (DihedralGroup 4))) zpowers_two_le_center_zmod4 θ_D
  let inrD := Group.CentralProduct.inr
    (le_refl (Subgroup.center (DihedralGroup 4))) zpowers_two_le_center_zmod4 θ_D
  let inlQ := Group.CentralProduct.inl
    (le_refl (Subgroup.center (QuaternionGroup 2))) zpowers_two_le_center_zmod4 θ_Q
  let inrQ := Group.CentralProduct.inr
    (le_refl (Subgroup.center (QuaternionGroup 2))) zpowers_two_le_center_zmod4 θ_Q
  have hr_pow : ∀ i : ZMod 4, (DihedralGroup.r i) = (DihedralGroup.r 1) ^ i.val := fun i ↦ by
    fin_cases i <;> decide
  have hsr_eq : ∀ i : ZMod 4,
      (DihedralGroup.sr i) = (DihedralGroup.r 1) ^ (-i).val * DihedralGroup.sr 0 := fun i ↦ by
    fin_cases i <;> decide
  have ha_pow : ∀ i : ZMod (2 * 2),
      (QuaternionGroup.a (n := 2) i) = (QuaternionGroup.a 1) ^ i.val := fun i ↦ by
    fin_cases i <;> decide
  have hxa_eq : ∀ i : ZMod (2 * 2),
      (QuaternionGroup.xa (n := 2) i) = QuaternionGroup.xa 0 * (QuaternionGroup.a 1) ^ i.val :=
    fun i ↦ by fin_cases i <;> decide
  have hc31 : Multiplicative.ofAdd (3 : ZMod 4) * Multiplicative.ofAdd 1 = 1 := by decide
  have hc13 : Multiplicative.ofAdd (1 : ZMod 4) * Multiplicative.ofAdd 3 = 1 := by decide
  have hD_r1 : d8CentralC4_toL (d8CentralC4_toR (inlD (.r 1))) = inlD (.r 1) := by
    dsimp only [d8CentralC4_toR, d8CentralC4_toL, inlD, inlQ]
    rw [centralProductLiftHom_inl, dihedralFourLiftHom_r, show (1 : ZMod 4).val = 1 from rfl,
      pow_one, centralProductLiftHom_inl, QuaternionGroup.liftHom_a_one]
  have hD_sr0 : d8CentralC4_toL (d8CentralC4_toR (inlD (.sr 0))) = inlD (.sr 0) := by
    dsimp only [d8CentralC4_toR, d8CentralC4_toL, inlD, inrD, inlQ, inrQ]
    rw [centralProductLiftHom_inl, dihedralFourLiftHom_sr, show (-(0 : ZMod 4)).val = 0 from rfl,
      pow_zero, one_mul, map_mul, centralProductLiftHom_inl, centralProductLiftHom_inr,
      QuaternionGroup.liftHom_xa_zero, mul_assoc, ← map_mul, hc31, map_one, mul_one]
  have hQ_a1 : d8CentralC4_toR (d8CentralC4_toL (inlQ (.a 1))) = inlQ (.a 1) := by
    dsimp only [d8CentralC4_toR, d8CentralC4_toL, inlD, inlQ]
    rw [centralProductLiftHom_inl, QuaternionGroup.liftHom_a_one, centralProductLiftHom_inl,
      dihedralFourLiftHom_r, show (1 : ZMod 4).val = 1 from rfl, pow_one]
  have hQ_xa0 : d8CentralC4_toR (d8CentralC4_toL (inlQ (.xa 0))) = inlQ (.xa 0) := by
    dsimp only [d8CentralC4_toR, d8CentralC4_toL, inlD, inrD, inlQ, inrQ]
    rw [centralProductLiftHom_inl, QuaternionGroup.liftHom_xa_zero, map_mul,
      centralProductLiftHom_inl, centralProductLiftHom_inr, dihedralFourLiftHom_sr,
      show (-(0 : ZMod 4)).val = 0 from rfl, pow_zero, one_mul, mul_assoc, ← map_mul, hc13,
      map_one, mul_one]
  refine centralProductMulEquivOfLift _ zpowers_two_le_center_zmod4 θ_D
    _ zpowers_two_le_center_zmod4 θ_Q d8CentralC4_toR d8CentralC4_toL ?_ ?_ ?_ ?_
  · rintro (i | i)
    · rw [hr_pow i]; change d8CentralC4_toL (d8CentralC4_toR (inlD _)) = inlD _
      rw [map_pow, map_pow, map_pow, hD_r1]
    · rw [hsr_eq i]; change d8CentralC4_toL (d8CentralC4_toR (inlD _)) = inlD _
      rw [map_mul, map_pow, map_mul, map_pow, map_mul, map_pow, hD_r1, hD_sr0]
  · intro b; change d8CentralC4_toL (d8CentralC4_toR (inrD b)) = inrD b
    dsimp only [d8CentralC4_toR, d8CentralC4_toL, inrD, inrQ]
    rw [centralProductLiftHom_inr, centralProductLiftHom_inr]
  · rintro (i | i)
    · rw [ha_pow i]; change d8CentralC4_toR (d8CentralC4_toL (inlQ _)) = inlQ _
      rw [map_pow, map_pow, map_pow, hQ_a1]
    · rw [hxa_eq i]; change d8CentralC4_toR (d8CentralC4_toL (inlQ _)) = inlQ _
      rw [map_mul, map_pow, map_mul, map_pow, map_mul, map_pow, hQ_xa0, hQ_a1]
  · intro b; change d8CentralC4_toR (d8CentralC4_toL (inrQ b)) = inrQ b
    dsimp only [d8CentralC4_toR, d8CentralC4_toL, inrD, inrQ]
    rw [centralProductLiftHom_inr, centralProductLiftHom_inr]

/-- Factor-exchange isomorphism $D_8 \circ C_4 \simeq_* Q_8 \circ C_4$ (`main.tex` line 124). -/
noncomputable def d8CentralC4MulEquivQ8CentralC4 :
    D8PowC4 1 ≃*
      Group.CentralProduct (le_refl (Subgroup.center (QuaternionGroup 2)))
        (by rw [Subgroup.center_eq_top]; exact le_top)
        (centerIsoCyclicPrimeSq isExtraspecialPGroup_two_quaternionGroup_two) :=
  (centralProductMulEquivOfMulEquivOfOrderTwo (natCard_zpowers_primeSq 2)
    (le_refl _) (by rw [Subgroup.center_eq_top]; exact le_top)
    (le_refl _) (by rw [Subgroup.center_eq_top]; exact le_top)
    _ (centerIsoCyclicPrimeSq isExtraspecialPGroup_two_dihedralGroup_four)
    (MulEquiv.refl (DihedralGroup 4)) (MulEquiv.refl _) (MulEquiv.refl _) (MulEquiv.refl _)
    (fun _ ↦ rfl) (fun _ ↦ rfl)).trans d8CentralC4Aux

/-- Isomorphism $D_8^{\circ n} \circ C_4 \simeq_* (D_8^{\circ (n-1)} \circ Q_8) \circ C_4$ for
$n \ge 1$ (`main.tex` line 124). -/
noncomputable def d8PowC4MulEquivD8PowQ8CentralC4 {n : ℕ} (hn : 1 ≤ n) :
    D8PowC4 n ≃*
      Group.CentralProduct (le_refl (Subgroup.center (D8PowQ8 n)))
        (by rw [Subgroup.center_eq_top]; exact le_top)
        (centerIsoCyclicPrimeSq (isExtraspecialPGroup_d8PowQ8 hn)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hZ₄ : Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 4)) ≤
      Subgroup.center (Multiplicative (ZMod 4)) := by rw [Subgroup.center_eq_top]; exact le_top
  refine Nat.leRec (motive := fun m hm ↦ D8PowC4 m ≃*
      Group.CentralProduct (le_refl (Subgroup.center (D8PowQ8 m))) hZ₄
        (centerIsoCyclicPrimeSq (isExtraspecialPGroup_d8PowQ8 hm)))
    (show D8PowC4 1 ≃* Group.CentralProduct (le_refl (Subgroup.center (QuaternionGroup 2))) hZ₄
        (centerIsoCyclicPrimeSq isExtraspecialPGroup_two_quaternionGroup_two) from
      d8CentralC4MulEquivQ8CentralC4) (fun {m} hm ih ↦ ?_) hn
  have hQm := (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8PowQ8 hm)).2.2.2
  have hQm1 := (isExtraspecialPGroup_iff.mp
    (isExtraspecialPGroup_d8PowQ8 (by omega : 1 ≤ m + 1))).2.2.2
  let θ₁₂ := centerIsoOfPrimeOrder
    (isExtraspecialPGroup_iff.mp isExtraspecialPGroup_two_dihedralGroup_four).2.2.2 hQm
  let θ₂₃ := centerIsoCyclicPrimeSq (isExtraspecialPGroup_d8PowQ8 hm)
  let G₂₃ := Group.CentralProduct (le_refl (Subgroup.center (D8PowQ8 m))) hZ₄ θ₂₃
  have hmap_comm : (commutator (D8PowC4 m)).map ih.toMonoidHom = commutator G₂₃ := by
    rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator,
      Subgroup.map_top_of_surjective _ ih.surjective]
  have hcomm_card : Nat.card ↥(commutator G₂₃) = 2 :=
    (natCard_eq_of_equiv (MulEquiv.subgroupCongr hmap_comm).symm.toEquiv).trans <|
      (natCard_eq_of_equiv
        (Subgroup.equivMapOfInjective _ ih.toMonoidHom ih.injective).symm.toEquiv).trans
        (natCard_commutator_d8PowC4 hm)
  have hR : (Subgroup.center (D8PowQ8 m)).map
      (Group.CentralProduct.inl (le_refl _) hZ₄ θ₂₃) = commutator G₂₃ := by
    refine subgroup_eq_of_le_of_natCard_eq ?_ ?_
    · conv_lhs => arg 2; rw [← (isExtraspecialPGroup_iff.mp (isExtraspecialPGroup_d8PowQ8
        hm)).2.2.1]
      rw [_root_.commutator_def, _root_.commutator_def, Subgroup.map_commutator]
      exact Subgroup.commutator_mono le_top le_top
    · exact (natCard_eq_of_equiv (Subgroup.equivMapOfInjective _ _
        (Group.CentralProduct.inl_injective _ _ θ₂₃)).symm.toEquiv).trans
        (hQm.trans hcomm_card.symm)
  have hcomm_R : commutator G₂₃ ≤ Subgroup.center G₂₃ := by
    rw [← hR]; rintro _ ⟨z, hz, rfl⟩; exact inl_mem_center_of_mem_center _ hZ₄ θ₂₃ hz
  let θ' := (centerIsoCommutatorD8PowC4 hm).trans
    ((Subgroup.equivMapOfInjective _ ih.toMonoidHom ih.injective).trans
      (MulEquiv.subgroupCongr hmap_comm))
  refine (d8PowC4SuccMulEquiv hm).trans ?_
  refine (centralProductMulEquivOfMulEquivOfOrderTwo hcomm_card
    (le_refl _) (commutator_le_center_d8PowC4 hm) (le_refl _) hcomm_R
    (centerIsoCommutatorD8PowC4 hm) θ' (MulEquiv.refl (DihedralGroup 4)) ih (MulEquiv.refl _)
    ((Subgroup.equivMapOfInjective _ ih.toMonoidHom ih.injective).trans
      (MulEquiv.subgroupCongr hmap_comm))
    (fun _ ↦ rfl) (fun _ ↦ rfl)).trans ?_
  exact (centralProductAssocOrderTwo (le_refl _) hZ₄ hcomm_R
    hQm (natCard_zpowers_primeSq 2) hQm1 hcomm_card θ₁₂ θ₂₃ _ _
    (d8PowQ8SuccMulEquiv hm) (MulEquiv.refl G₂₃)
    (by rw [hR]; exact Subgroup.map_id _)).symm

lemma centralProduct_commute_anti_swap {G₁ G₂ P : Type*} [Group G₁] [Group G₂] [Group P]
    (inl : G₁ →* P) (inr : G₂ →* P) (hcomm : ∀ a b, Commute (inl a) (inr b))
    (x₁ y₁ z₁ : G₁) (x₂ y₂ z₂ : G₂)
    (hz : inl z₁ = inr z₂) (hz1 : z₁ * z₁ = 1)
    (h1 : x₁ * y₁ = z₁ * (y₁ * x₁)) (h2 : y₂ * x₂ = z₂ * (x₂ * y₂)) :
    Commute (inl x₁ * inr y₂) (inr x₂ * inl y₁) := by
  unfold Commute SemiconjBy
  calc (inl x₁ * inr y₂) * (inr x₂ * inl y₁)
      = inl x₁ * (inr (y₂ * x₂) * inl y₁) := by rw [mul_assoc, ← mul_assoc (inr _), ← map_mul]
    _ = inl (x₁ * y₁) * inr (y₂ * x₂) := by
          rw [(hcomm y₁ (y₂ * x₂)).symm.eq, ← mul_assoc, ← map_mul]
    _ = inl z₁ * (inl (y₁ * x₁) * inr z₂) * inr (x₂ * y₂) := by
          rw [h1, h2, map_mul inl, map_mul inr]; simp only [mul_assoc]
    _ = (inl z₁ * inl z₁) * (inl (y₁ * x₁) * inr (x₂ * y₂)) := by
          rw [(hcomm (y₁ * x₁) z₂).eq, ← hz]; simp only [mul_assoc]
    _ = (inr x₂ * inl y₁) * (inl x₁ * inr y₂) := by
          rw [← map_mul, hz1, map_one, one_mul, map_mul, map_mul, mul_assoc,
            ← mul_assoc (inl x₁), (hcomm x₁ x₂).eq, ← mul_assoc (inl y₁),
            ← mul_assoc (inl y₁) (inr x₂), (hcomm y₁ x₂).symm.eq, mul_assoc]

/-- Factor-exchange isomorphism $Q_8 \circ Q_8 \simeq_* D_8 \circ D_8$ (`main.tex` line 124 /
Lemma 2.1(i) for $p = 2$). -/
noncomputable def q8CentralQ8MulEquivD8CentralD8 :
    Group.CentralProduct (le_refl (Subgroup.center (QuaternionGroup 2)))
        (le_refl (Subgroup.center (QuaternionGroup 2))) (MulEquiv.refl _) ≃*
      Group.CentralProduct (le_refl (Subgroup.center (DihedralGroup 4)))
        (le_refl (Subgroup.center (DihedralGroup 4))) (MulEquiv.refl _) := by
  let hZQ := le_refl (Subgroup.center (QuaternionGroup 2))
  let hZD := le_refl (Subgroup.center (DihedralGroup 4))
  let inlQ := Group.CentralProduct.inl hZQ hZQ (MulEquiv.refl _)
  let inrQ := Group.CentralProduct.inr hZQ hZQ (MulEquiv.refl _)
  let inlD := Group.CentralProduct.inl hZD hZD (MulEquiv.refl _)
  let inrD := Group.CentralProduct.inr hZD hZD (MulEquiv.refl _)
  have ha2_mem : (QuaternionGroup.a (n := 2) 2) ∈ Subgroup.center (QuaternionGroup 2) :=
    (mem_center_quaternionTwo_iff _).mpr (Or.inr rfl)
  have hr2_mem : (DihedralGroup.r (2 : ZMod 4)) ∈ Subgroup.center (DihedralGroup 4) :=
    (mem_center_dihedralFour_iff _).mpr (Or.inr rfl)
  have ha2_eq : inlQ (.a 2) = inrQ (.a 2) :=
    Group.CentralProduct.inl_coe_eq_inr_theta hZQ hZQ (MulEquiv.refl _) ⟨.a 2, ha2_mem⟩
  have hr2_eq : inlD (.r 2) = inrD (.r 2) :=
    Group.CentralProduct.inl_coe_eq_inr_theta hZD hZD (MulEquiv.refl _) ⟨.r 2, hr2_mem⟩
  have hcommQ := Group.CentralProduct.commute_inl_inr hZQ hZQ (MulEquiv.refl _)
  have hcommD := Group.CentralProduct.commute_inl_inr hZD hZD (MulEquiv.refl _)
  let φ₁ := q8ToD8CentralFactor inlD inrD hcommD hr2_eq
  let φ₂ := q8ToD8CentralFactor inrD inlD (fun x y ↦ (hcommD y x).symm) hr2_eq.symm
  let ψ₁ := d8ToQ8CentralFactor inlQ inrQ hcommQ ha2_eq
  let ψ₂ := d8ToQ8CentralFactor inrQ inlQ (fun x y ↦ (hcommQ y x).symm) ha2_eq.symm
  have hD_xx : Commute (inlD (.sr 0) * inrD (.r 3)) (inrD (.sr 0) * inlD (.r 3)) :=
    centralProduct_commute_anti_swap inlD inrD hcommD (.sr 0) (.r 3) (.r 2) (.sr 0) (.r 3) (.r 2)
      hr2_eq (by decide) (by decide) (by decide)
  have hQ_xx : Commute (inlQ (.xa 0) * inrQ (.a 1)) (inrQ (.xa 0) * inlQ (.a 1)) :=
    centralProduct_commute_anti_swap inlQ inrQ hcommQ (.xa 0) (.a 1) (.a 2) (.xa 0) (.a 1) (.a 2)
      ha2_eq (by decide) (by decide) (by decide)
  have ha_pow : ∀ i : ZMod (2 * 2),
      (QuaternionGroup.a (n := 2) i) = (QuaternionGroup.a 1) ^ i.val := fun i ↦ by
    fin_cases i <;> decide
  have hxa_eq : ∀ i : ZMod (2 * 2),
      (QuaternionGroup.xa (n := 2) i) = QuaternionGroup.xa 0 * (QuaternionGroup.a 1) ^ i.val :=
    fun i ↦ by fin_cases i <;> decide
  have hr_pow : ∀ i : ZMod 4, (DihedralGroup.r i) = (DihedralGroup.r 1) ^ i.val := fun i ↦ by
    fin_cases i <;> decide
  have hsr_eq : ∀ i : ZMod 4,
      (DihedralGroup.sr i) = (DihedralGroup.r 1) ^ (-i).val * DihedralGroup.sr 0 := fun i ↦ by
    fin_cases i <;> decide
  have hφ₁_a : φ₁ (.a (n := 2) 1) = inlD (.r 1) := QuaternionGroup.liftHom_a_one _ _ _
  have hφ₁_x : φ₁ (.xa (n := 2) 0) = inlD (.sr 0) * inrD (.r 3) :=
    QuaternionGroup.liftHom_xa_zero _ _ _
  have hφ₂_a : φ₂ (.a (n := 2) 1) = inrD (.r 1) := QuaternionGroup.liftHom_a_one _ _ _
  have hφ₂_x : φ₂ (.xa (n := 2) 0) = inrD (.sr 0) * inlD (.r 3) :=
    QuaternionGroup.liftHom_xa_zero _ _ _
  have hψ₁_r : ψ₁ (DihedralGroup.r 1) = inlQ (QuaternionGroup.a 1) := by
    dsimp only [ψ₁, d8ToQ8CentralFactor]; rw [dihedralFourLiftHom_r]; exact pow_one _
  have hψ₁_s : ψ₁ (DihedralGroup.sr 0) =
      inlQ (QuaternionGroup.xa 0) * inrQ (QuaternionGroup.a 1) := by
    dsimp only [ψ₁, d8ToQ8CentralFactor]
    rw [dihedralFourLiftHom_sr, show (-(0 : ZMod 4)).val = 0 from rfl, pow_zero, one_mul]
  have hψ₂_r : ψ₂ (DihedralGroup.r 1) = inrQ (QuaternionGroup.a 1) := by
    dsimp only [ψ₂, d8ToQ8CentralFactor]; rw [dihedralFourLiftHom_r]; exact pow_one _
  have hψ₂_s : ψ₂ (DihedralGroup.sr 0) =
      inrQ (QuaternionGroup.xa 0) * inlQ (QuaternionGroup.a 1) := by
    dsimp only [ψ₂, d8ToQ8CentralFactor]
    rw [dihedralFourLiftHom_sr, show (-(0 : ZMod 4)).val = 0 from rfl, pow_zero, one_mul]
  have hD_11 : ∀ i j : ℕ, Commute (φ₁ (.a 1) ^ i) (φ₂ (.a 1) ^ j) := fun i j ↦ by
    rw [hφ₁_a, hφ₂_a]; exact ((hcommD (.r 1) (.r 1)).pow_left i).pow_right j
  have hD_1x : ∀ i : ℕ, Commute (φ₁ (.a 1) ^ i) (φ₂ (.xa 0)) := fun i ↦ by
    rw [hφ₁_a, hφ₂_x]; exact (Commute.mul_right (hcommD (.r 1) (.sr 0))
      (Commute.map (show (DihedralGroup.r (1 : ZMod 4)) * .r 3 = .r 3 * .r 1 from by decide)
        inlD)).pow_left i
  have hD_x1 : ∀ j : ℕ, Commute (φ₁ (.xa (n := 2) 0)) (φ₂ (.a (n := 2) 1) ^ j) := fun j ↦ by
    rw [hφ₁_x, hφ₂_a]; exact (Commute.mul_left (hcommD (.sr 0) (.r 1))
      (Commute.map (show (DihedralGroup.r (3 : ZMod 4)) * .r 1 = .r 1 * .r 3 from by decide)
        inrD)).pow_right j
  have hD_xx' : Commute (φ₁ (.xa (n := 2) 0)) (φ₂ (.xa (n := 2) 0)) := by
    rw [hφ₁_x, hφ₂_x]; exact hD_xx
  have hQ_11 : ∀ i j : ℕ, Commute (ψ₁ (.r 1) ^ i) (ψ₂ (.r 1) ^ j) := fun i j ↦ by
    rw [hψ₁_r, hψ₂_r]; exact ((hcommQ (.a 1) (.a 1)).pow_left i).pow_right j
  have hQ_1s : ∀ i : ℕ, Commute (ψ₁ (.r 1) ^ i) (ψ₂ (.sr 0)) := fun i ↦ by
    rw [hψ₁_r, hψ₂_s]; exact (Commute.mul_right (hcommQ (.a 1) (.xa 0)) (Commute.refl _)).pow_left i
  have hQ_s1 : ∀ j : ℕ, Commute (ψ₁ (.sr 0)) (ψ₂ (.r (1 : ZMod 4)) ^ j) := fun j ↦ by
    rw [hψ₁_s, hψ₂_r]; exact (Commute.mul_left (hcommQ (.xa 0) (.a 1)) (Commute.refl _)).pow_right j
  have hQ_xx' : Commute (ψ₁ (.sr 0)) (ψ₂ (.sr 0)) := by rw [hψ₁_s, hψ₂_s]; exact hQ_xx
  let toR := centralProductLiftHom hZQ hZQ (MulEquiv.refl _) φ₁ φ₂
    (fun a b ↦ by
      rcases a with i | i <;> rcases b with j | j
      · rw [ha_pow i, ha_pow j, map_pow, map_pow]; exact hD_11 _ _
      · rw [ha_pow i, hxa_eq j, map_pow, map_mul, map_pow]
        exact Commute.mul_right (hD_1x _) (hD_11 _ _)
      · rw [hxa_eq i, ha_pow j, map_mul, map_pow, map_pow]
        exact Commute.mul_left (hD_x1 _) (hD_11 _ _)
      · rw [hxa_eq i, hxa_eq j, map_mul, map_mul, map_pow, map_pow]
        exact Commute.mul_left (Commute.mul_right hD_xx' (hD_x1 _))
          (Commute.mul_right (hD_1x _) (hD_11 _ _)))
    (fun z ↦ by
      rcases (mem_center_quaternionTwo_iff z.1).mp z.2 with h0 | h2
      · have hz0 : z = 1 := Subtype.ext h0; rw [hz0]; simp
      · have hz2 : z = ⟨.a 2, ha2_mem⟩ := Subtype.ext h2
        rw [hz2]; change φ₁ (.a 2) = φ₂ (.a 2)
        rw [show (QuaternionGroup.a (n := 2) 2) = (QuaternionGroup.a 1) ^ (2 : ℕ) from rfl,
          map_pow, map_pow, hφ₁_a, hφ₂_a, ← map_pow, ← map_pow]; exact hr2_eq)
  let toL := centralProductLiftHom hZD hZD (MulEquiv.refl _) ψ₁ ψ₂
    (fun a b ↦ by
      rcases a with i | i <;> rcases b with j | j
      · rw [hr_pow i, hr_pow j, map_pow, map_pow]; exact hQ_11 _ _
      · rw [hr_pow i, hsr_eq j, map_pow, map_mul, map_pow]
        exact Commute.mul_right (hQ_11 _ _) (hQ_1s _)
      · rw [hsr_eq i, hr_pow j, map_mul, map_pow, map_pow]
        exact Commute.mul_left (hQ_11 _ _) (hQ_s1 _)
      · rw [hsr_eq i, hsr_eq j, map_mul, map_mul, map_pow, map_pow]
        exact Commute.mul_left (Commute.mul_right (hQ_11 _ _) (hQ_1s _))
          (Commute.mul_right (hQ_s1 _) hQ_xx'))
    (fun z ↦ by
      rcases (mem_center_dihedralFour_iff z.1).mp z.2 with h0 | h2
      · have hz0 : z = 1 := Subtype.ext h0; rw [hz0]; simp
      · have hz2 : z = ⟨.r 2, hr2_mem⟩ := Subtype.ext h2
        rw [hz2]; change ψ₁ (.r 2) = ψ₂ (.r 2)
        rw [show (DihedralGroup.r (2 : ZMod 4)) = (DihedralGroup.r 1) ^ (2 : ℕ) from rfl,
          map_pow, map_pow, hψ₁_r, hψ₂_r, ← map_pow, ← map_pow]; exact ha2_eq)
  have hL_a1 : toL (toR (inlQ (.a 1))) = inlQ (.a 1) := by
    dsimp only [toR, toL]; rw [centralProductLiftHom_inl, hφ₁_a, centralProductLiftHom_inl, hψ₁_r]
  have hL_xa0 : toL (toR (inlQ (.xa 0))) = inlQ (.xa 0) := by
    have hr3 : (DihedralGroup.r (3 : ZMod 4)) = (DihedralGroup.r 1) ^ (3 : ℕ) := rfl
    dsimp only [toR, toL]
    rw [centralProductLiftHom_inl, hφ₁_x, map_mul, centralProductLiftHom_inl,
      centralProductLiftHom_inr, hr3, map_pow, hψ₁_s, hψ₂_r, mul_assoc, ← map_pow, ← map_mul,
      show (QuaternionGroup.a (n := 2) 1) * .a 1 ^ (3 : ℕ) = 1 by decide, map_one, mul_one]
  have hR_a1 : toL (toR (inrQ (.a 1))) = inrQ (.a 1) := by
    dsimp only [toR, toL]; rw [centralProductLiftHom_inr, hφ₂_a, centralProductLiftHom_inr, hψ₂_r]
  have hR_xa0 : toL (toR (inrQ (.xa 0))) = inrQ (.xa 0) := by
    have hr3 : (DihedralGroup.r (3 : ZMod 4)) = (DihedralGroup.r 1) ^ (3 : ℕ) := rfl
    dsimp only [toR, toL]
    rw [centralProductLiftHom_inr, hφ₂_x, map_mul, centralProductLiftHom_inr,
      centralProductLiftHom_inl, hr3, map_pow, hψ₂_s, hψ₁_r, mul_assoc, ← map_pow, ← map_mul,
      show (QuaternionGroup.a (n := 2) 1) * .a 1 ^ (3 : ℕ) = 1 by decide, map_one, mul_one]
  have hD_r1 : toR (toL (inlD (.r 1))) = inlD (.r 1) := by
    dsimp only [toR, toL]; rw [centralProductLiftHom_inl, hψ₁_r, centralProductLiftHom_inl, hφ₁_a]
  have hD_sr0 : toR (toL (inlD (.sr 0))) = inlD (.sr 0) := by
    dsimp only [toR, toL]
    rw [centralProductLiftHom_inl, hψ₁_s, map_mul, centralProductLiftHom_inl,
      centralProductLiftHom_inr, hφ₁_x, hφ₂_a, mul_assoc, ← map_mul,
      show (DihedralGroup.r (3 : ZMod 4)) * .r 1 = 1 by decide, map_one, mul_one]
  have hDR_r1 : toR (toL (inrD (.r 1))) = inrD (.r 1) := by
    dsimp only [toR, toL]; rw [centralProductLiftHom_inr, hψ₂_r, centralProductLiftHom_inr, hφ₂_a]
  have hDR_sr0 : toR (toL (inrD (.sr 0))) = inrD (.sr 0) := by
    dsimp only [toR, toL]
    rw [centralProductLiftHom_inr, hψ₂_s, map_mul, centralProductLiftHom_inr,
      centralProductLiftHom_inl, hφ₂_x, hφ₁_a, mul_assoc, ← map_mul,
      show (DihedralGroup.r (3 : ZMod 4)) * .r 1 = 1 by decide, map_one, mul_one]
  refine centralProductMulEquivOfLift hZQ hZQ (MulEquiv.refl _) hZD hZD (MulEquiv.refl _)
    toR toL ?_ ?_ ?_ ?_
  · rintro (i | i)
    · rw [ha_pow i]; change toL (toR (inlQ _)) = inlQ _; rw [map_pow, map_pow, map_pow, hL_a1]
    · rw [hxa_eq i]; change toL (toR (inlQ _)) = inlQ _
      rw [map_mul, map_pow, map_mul, map_pow, map_mul, map_pow, hL_xa0, hL_a1]
  · rintro (i | i)
    · rw [ha_pow i]; change toL (toR (inrQ _)) = inrQ _; rw [map_pow, map_pow, map_pow, hR_a1]
    · rw [hxa_eq i]; change toL (toR (inrQ _)) = inrQ _
      rw [map_mul, map_pow, map_mul, map_pow, map_mul, map_pow, hR_xa0, hR_a1]
  · rintro (i | i)
    · rw [hr_pow i]; change toR (toL (inlD _)) = inlD _; rw [map_pow, map_pow, map_pow, hD_r1]
    · rw [hsr_eq i]; change toR (toL (inlD _)) = inlD _
      rw [map_mul, map_pow, map_mul, map_pow, map_mul, map_pow, hD_r1, hD_sr0]
  · rintro (i | i)
    · rw [hr_pow i]; change toR (toL (inrD _)) = inrD _; rw [map_pow, map_pow, map_pow, hDR_r1]
    · rw [hsr_eq i]; change toR (toL (inrD _)) = inrD _
      rw [map_mul, map_pow, map_mul, map_pow, map_mul, map_pow, hDR_r1, hDR_sr0]

end FactorExchangeIdentities

end Papers.arxiv_2405_04141

end
